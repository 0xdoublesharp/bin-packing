// Verify the publishable tarball in isolation, without relying on checkout files.
const {execFileSync}=require('node:child_process');
const {mkdtempSync,rmSync,readFileSync,mkdirSync,copyFileSync,readdirSync}=require('node:fs');
const {tmpdir}=require('node:os');
const assert=require('node:assert/strict');
const path=require('node:path');
const {packageContract}=require('./package-contract.cjs');
const work=mkdtempSync(path.join(tmpdir(),'bin-packing-package-'));
try {
  const cwd=path.resolve(__dirname,'../node');
  const npm=process.platform==='win32'?process.execPath:'npm';
  const npmPrefix=process.platform==='win32'?[process.env.npm_execpath?.endsWith('npm-cli.js')?process.env.npm_execpath:path.join(path.dirname(process.execPath),'node_modules/npm/bin/npm-cli.js')]:[];
  const packed=Object.values(JSON.parse(execFileSync(npm,[...npmPrefix,'--cache',path.join(work,'npm-cache'),'pack','--ignore-scripts','--json','--pack-destination',work],{cwd,encoding:'utf8'})))[0];
  for(const required of ['index.js','wrapper.js','wrapper.d.ts','README.md'])if(!packed.files.some(f=>f.path===required))throw new Error(`native package missing ${required}`);
  assert.ok(!packed.files.some(file=>file.path.endsWith('.node')),'wrapper tarball must not bundle platform .node binaries');
  const unpack=path.join(work,'unpack');mkdirSync(unpack);
  execFileSync('tar',['-xzf',path.join(work,packed.filename),'-C',unpack]);
  const manifest=JSON.parse(readFileSync(path.join(unpack,'package/package.json'),'utf8'));
  if(process.argv.includes('--release')) {
    const {parseTriple}=require('../node/node_modules/@napi-rs/cli');
    const targets=manifest.napi.targets.map(parseTriple);
    const expected=Object.fromEntries(targets.map(t=>[`${manifest.name}-${t.platformArchABI}`,manifest.version]));
    assert.deepEqual(manifest.optionalDependencies,expected,'wrapper must depend on every exact-version native package');
    for(const target of targets) {
      const dir=path.join(cwd,'npm',target.platformArchABI);
      const native=JSON.parse(readFileSync(path.join(dir,'package.json'),'utf8'));
      assert.equal(native.name,`${manifest.name}-${target.platformArchABI}`);
      assert.equal(native.version,manifest.version);
      assert.deepEqual(native.keywords,manifest.keywords);
      assert.equal(native.homepage,manifest.homepage);
      assert.deepEqual(native.bugs,manifest.bugs);
      const readme=readFileSync(path.join(dir,'README.md'),'utf8');
      assert.ok(readme.startsWith('# '+native.name+'\n'));
      assert.ok(readme.includes('https://www.npmjs.com/package/'+manifest.name));
      const binary=`${manifest.napi.binaryName}.${target.platformArchABI}.node`;
      assert.equal(native.main,binary);
      assert.ok(readFileSync(path.join(dir,binary)).length>0,'native artifact must be present');
      const tar=Object.values(JSON.parse(execFileSync(npm,[...npmPrefix,'--cache',path.join(work,'npm-cache'),'pack','--ignore-scripts','--json','--pack-destination',work],{cwd:dir,encoding:'utf8'})))[0];
      assert.ok(tar.files.some(file=>file.path===binary),'platform tarball must include its binary');
      for(const file of ['README.md','LICENSE'])assert.ok(tar.files.some(f=>f.path===file),`platform tarball missing ${file}`);
      const destination=path.join(unpack,'package/node_modules',native.name);
      mkdirSync(destination,{recursive:true});
      execFileSync('tar',['-xzf',path.join(work,tar.filename),'-C',destination,'--strip-components=1']);
    }
    const api=require(path.join(unpack,'package'));
    packageContract(api);
    assert.equal(api.version(),manifest.version,'native binary version must match its package');
    console.log('All native tarballs validated; wrapper loaded through platform dependencies');
  } else {
    const binaries=readdirSync(cwd).filter(file=>file.startsWith(`${manifest.napi.binaryName}.`)&&file.endsWith('.node'));
    assert.ok(binaries.length>0,'local build must produce a platform .node binary');
    for(const binary of binaries)copyFileSync(path.join(cwd,binary),path.join(unpack,'package',binary));
    const api=require(path.join(unpack,'package'));
    packageContract(api);
    assert.equal(api.version(),manifest.version,'native binary version must match its package');
  }
  console.log(JSON.stringify({package:manifest.name,packed_files:packed.files.length,contract:'passed'}));
} finally {rmSync(work,{recursive:true,force:true});}
