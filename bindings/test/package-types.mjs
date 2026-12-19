// Compile real runtime output against every public package declaration.
import {createRequire} from 'node:module';
import {readFile,writeFile,mkdtemp,rm} from 'node:fs/promises';
import {tmpdir} from 'node:os';
import {join,resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {execFileSync} from 'node:child_process';
const require=createRequire(import.meta.url);
const {packageContract}=require('./package-contract.cjs');
const base=fileURLToPath(new URL('..',import.meta.url));
const metadata=JSON.parse(await readFile(join(base,'wasm/package.json'),'utf8'));
function signatureSource(alias, values, hasJson = false) {
  const declarations=[
    ['indexed2d','solve2dIndexed','TwoDProblem','TwoDOptions','IndexedSolution2D'],
    ['candidates2d','solve2dCandidates','TwoDProblem','TwoDOptions','IndexedSolution2D[]'],
    ['grid2d','solve2dGridRefined','TwoDProblem','TwoDOptions','RefinedSolution2D'],
    ['adaptive2d','solve2dAdaptive','TwoDProblem','AdaptiveOptions2D','AdaptiveSolution2D'],
    ['restarted2d','solve2dRestarted','TwoDProblem','AdaptiveOptions2D','AdaptiveSolution2D'],
    ['refined2d','solve2dRefined','TwoDProblem','AdaptiveOptions2D','AdaptiveSolution2D'],
    ['optimized1d','solve1dOptimized','OptimizationProblem1D','OptimizationOptions','OptimizedSolution1D'],
    ['optimized2d','solve2dOptimized','OptimizationProblem2D','OptimizationOptions','OptimizedSolution2D'],
    ['optimized3d','solve3dOptimized','OptimizationProblem3D','OptimizationOptions','OptimizedSolution3D'],
    ['staged2d','solve2dStaged','StagedProblem2D','StagedOptions2D','StagedSolution2D'],
    ['stagedOptimized2d','solve2dStagedOptimized','OptimizationProblemStaged2D','OptimizationOptions','OptimizedSolutionStaged2D'],
    ['loading3d','solve3dLoading','LoadingProblem3D','LoadingOptions3D','LoadingSolution3D'],
    ['loadingOptimized3d','solve3dLoadingOptimized','OptimizationProblemLoading3D','OptimizationOptions','OptimizedSolutionLoading3D'],
    ['irregular','solveIrregular','IrregularProblem','IrregularOptions','IrregularSolution'],
  ];
  const baseSolvers = [
    [1, 'solve1d', 'OneDProblem', 'OneDOptions', 'OneDSolution', 'OneDAlgorithm'],
    [2, 'solve2d', 'TwoDProblem', 'TwoDOptions', 'TwoDSolution', 'TwoDAlgorithm'],
    [3, 'solve3d', 'ThreeDProblem', 'ThreeDOptions', 'ThreeDSolution', 'ThreeDAlgorithm'],
  ].map(([dim, fn, input, options, output, algo]) =>
    values[dim]
      ? `const ${alias}${fn}Sig: (problem: ${alias}.${input}, options?: ${alias}.${options} | null) => ${alias}.${output} = ${alias}.${fn};\n`
        + `const ${alias}${algo}: ${alias}.${algo} = 'auto';\n`
      : ''
  ).join('');
  const lowerBound = values[2]
    ? `const ${alias}LowerBound2d: (problem: ${alias}.TwoDProblem) => number = ${alias}.lowerBound2d;\n`
    : `// @ts-expect-error lowerBound2d is excluded when 2D is excluded.\n${alias}.lowerBound2d;\n`;
  const limits = values.candidates2d ?
    `const ${alias}Budgets: ${alias}.CandidateOptions2D[] = [{}, {max_waste_area: 0}, {max_waste_area: null}];\n`
    + `const ${alias}CandidatesLimits: (problem: ${alias}.TwoDProblem, options?: ${alias}.TwoDOptions | null, limits?: ${alias}.CandidateOptions2D | null) => ${alias}.IndexedSolution2D[] = ${alias}.solve2dCandidates;\n`
    + `const ${alias}GridLimits: (problem: ${alias}.TwoDProblem, options?: ${alias}.TwoDOptions | null, limits?: ${alias}.TwoDRefineOptions | null) => ${alias}.RefinedSolution2D = ${alias}.solve2dGridRefined;\n`
    + `// @ts-expect-error limits use numeric areas\nconst ${alias}Invalid: ${alias}.CandidateOptions2D = {max_waste_area: '8'};\n` : '';
  const jsonFns = ['solve1dJson', 'solve2dJson', 'solve3dJson', 'solveIrregularJson'].map(fn =>
    hasJson
      ? `const ${alias}${fn}: (problem_json: string, options_json?: string | null) => string = ${alias}.${fn};\n`
      : `// @ts-expect-error JSON helpers are only exported on the combined WASM build.\n${alias}.${fn};\n`
  ).join('');
  const volume = values[3] ?
    `function ${alias}Waste(s: ${alias}.ThreeDSolution): bigint { return BigInt(s.total_waste_volume_exact ?? s.total_waste_volume); }\n` : '';
  return baseSolvers + lowerBound + limits + jsonFns + volume + declarations.map(([key,fn,input,options,output])=>{
    if(!values[key])return `// @ts-expect-error This dimension is excluded from the package.\n${alias}.${fn};\n`;
    return `const ${alias}${fn}: (problem: ${alias}.${input}, options?: ${alias}.${options} | null) => ${alias}.${output} = ${alias}.${fn};\n`
      + `const ${alias}${key}: ${alias}.${output} = ${JSON.stringify(values[key])};\n`;
  }).join('');
}
const work=await mkdtemp(join(tmpdir(),'bin-packing-types-'));
try {
  let source='';let index=0;
  for(const [subpath,entry]of Object.entries(metadata.exports)) {
    if(!entry.types)continue;
    const prefix=['one-d','two-d','three-d','irregular'].find(d=>subpath.includes(d));
    const dimensions=prefix?[prefix==='irregular'?'irregular':['one-d','two-d','three-d'].indexOf(prefix)+1]:[1,2,3,'irregular'];
    const api=require(join(base,`wasm/dist/${prefix?prefix+'/':''}nodejs/bin_packing_wasm.cjs`));
    const values=packageContract(api,dimensions);
    const alias=`P${index++}`;
    source+=`import * as ${alias} from ${JSON.stringify(resolve(base,'wasm',entry.default))};\n`;
    for(const dimension of dimensions.filter(d=>typeof d==='number'))source+=`const ${alias}D${dimension}: ${alias}.${['','OneD','TwoD','ThreeD'][dimension]}Solution = ${JSON.stringify(values[dimension])};\n`;
    if(dimensions.includes(1))source+=`const ${alias}MinCost1D: ${alias}.OneDSolution = ${JSON.stringify(values.minCost1d)};\n`;
    if(dimensions.includes(2))source+=`const ${alias}Constrained2D: ${alias}.ConstrainedSolution2D = ${JSON.stringify(values.constrained2d)};\n`;
    if(dimensions.includes(3))source+=`const ${alias}Constrained3D: ${alias}.ConstrainedSolution3D = ${JSON.stringify(values.constrained3d)};\n`;
    if(dimensions.includes('irregular'))source+=`const ${alias}XY: ${alias}.IrregularObjective = 'open_dimension_xy';\n`;
    source+=signatureSource(alias,values,!prefix);
    if(subpath.endsWith('/web')) {
      source+=`const ${alias}Raw = ${alias}.initSync({module:new Uint8Array()});\nconst ${alias}Version: [number,number] = ${alias}Raw.version();\n`;
      for(const d of dimensions.filter(d=>typeof d==='number'))source+=`// @ts-expect-error raw ABI results are not ergonomic solution objects\nconst ${alias}Wrong${d}: ${alias}.${['','OneD','TwoD','ThreeD'][d]}Solution = ${alias}Raw.solve${d}d({},{});\n`;
      if(dimensions.includes('irregular'))source+=`// @ts-expect-error raw irregular ABI is not the ergonomic object API\nconst ${alias}WrongIrregular: ${alias}.IrregularSolution = ${alias}Raw.solveIrregular({},{});\n`;
    }
  }
  source+=`import * as Native from ${JSON.stringify(join(base,'node/wrapper'))};\n`;
  const values=packageContract(require('../node'));
  for(const d of [1,2,3])source+=`const Native${d}: Native.${['','OneD','TwoD','ThreeD'][d]}Solution = ${JSON.stringify(values[d])};\n`;
  source+=`const NativeMinCost1D: Native.OneDSolution = ${JSON.stringify(values.minCost1d)};\n`;
  source+=`const NativeConstrained2D: Native.ConstrainedSolution2D = ${JSON.stringify(values.constrained2d)};\nconst NativeConstrained3D: Native.ConstrainedSolution3D = ${JSON.stringify(values.constrained3d)};\n`;
  source+=signatureSource('Native',values,false);
  source+=`const NativeSolve1D: (problem: Native.OneDProblem, options?: Native.OneDOptions | null) => Native.OneDSolution = Native.solve1D;\n`;
  source+=`const NativeSolve2D: (problem: Native.TwoDProblem, options?: Native.TwoDOptions | null) => Native.TwoDSolution = Native.solve2D;\n`;
  source+=`const NativeSolve3D: (problem: Native.ThreeDProblem, options?: Native.ThreeDOptions | null) => Native.ThreeDSolution = Native.solve3D;\n`;
  const file=join(work,'contract.mts');await writeFile(file,source);
  const args=['--strict','--noEmit','--lib','es2022,dom','--moduleResolution','bundler','--module','esnext',file];
  if(process.argv[2])execFileSync(process.execPath,[resolve(process.argv[2]),...args],{stdio:'inherit'});
  else execFileSync('tsc',args,{stdio:'inherit'});
  console.log(`Type-checked ${index+1} package declarations against runtime values and raw web ABI.`);
} finally {await rm(work,{recursive:true,force:true});}
