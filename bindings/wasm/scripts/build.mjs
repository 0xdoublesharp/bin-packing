#!/usr/bin/env node
// Build the WASM package for bundler, web, and Node.js targets.
//
// `wasm-pack build` can only target one flavor at a time, so we fan out here
// and then normalize each target's output directory:
//
// 1. Delete the per-target package.json / README / LICENSE / .gitignore that
//    wasm-pack generates. We publish a single root package.json that
//    re-exports all three flavors via the `exports` map, not one per dir.
// 2. Overwrite wasm-bindgen's `any`-typed `.d.ts` with our hand-written one
//    that provides full IntelliSense on problems, options, and solutions.

import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { dirname, resolve } from 'node:path';
import { readFile, rm, readdir, unlink, stat, writeFile, rename } from 'node:fs/promises';

const here = dirname(fileURLToPath(import.meta.url));
const packageDir = resolve(here, '..');

const variants = [
  { name: 'irregular', distPrefix: 'dist/irregular', features: ['irregular'], types: 'types/irregular.d.ts' },
  {
    name: 'full',
    distPrefix: 'dist',
    features: ['one-d', 'two-d', 'three-d', 'irregular', 'json'],
    types: 'types/bin_packing_wasm.d.ts',
  },
  {
    name: 'one-d',
    distPrefix: 'dist/one-d',
    features: ['one-d'],
    types: 'types/one_d.d.ts',
  },
  {
    name: 'two-d',
    distPrefix: 'dist/two-d',
    features: ['two-d'],
    types: 'types/two_d.d.ts',
  },
  {
    name: 'three-d',
    distPrefix: 'dist/three-d',
    features: ['three-d'],
    types: 'types/three_d.d.ts',
  },
];

const targetFlavors = [
  { flag: 'bundler', subdir: 'bundler', glueFile: 'bin_packing_wasm_bg.js', hasInit: false, renameToCjs: false },
  { flag: 'web', subdir: 'web', glueFile: 'bin_packing_wasm.js', hasInit: true, renameToCjs: false },
  // wasm-pack's `nodejs` target emits CommonJS. Since the package declares
  // `"type": "module"`, we rename the emitted `.js` to `.cjs` so Node.js
  // picks the right loader regardless of consumer tsconfig/package settings.
  { flag: 'nodejs', subdir: 'nodejs', glueFile: 'bin_packing_wasm.js', hasInit: false, renameToCjs: true },
];

function run(command, args, cwd) {
  return new Promise((resolvePromise, rejectPromise) => {
    const child = spawn(command, args, {
      cwd,
      stdio: 'inherit',
      env: process.env,
    });
    child.on('error', rejectPromise);
    child.on('exit', (code) => {
      if (code === 0) resolvePromise();
      else rejectPromise(new Error(`${command} ${args.join(' ')} exited with code ${code}`));
    });
  });
}

async function removeIfExists(path) {
  try {
    await stat(path);
    await unlink(path);
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
}

async function dropPerTargetMetadata(outDir) {
  const outPath = resolve(packageDir, outDir);
  let entries;
  try {
    entries = await readdir(outPath);
  } catch (error) {
    if (error.code === 'ENOENT') return;
    throw error;
  }
  for (const entry of ['package.json', '.gitignore', 'README.md', 'LICENSE']) {
    if (entries.includes(entry)) {
      await removeIfExists(resolve(outPath, entry));
    }
  }
}

async function overrideTypes(outDir, hasInit, renameToCjs, typesPath, deduplicate) {
  const outPath = resolve(packageDir, outDir);
  const typedPath = resolve(packageDir, typesPath);
  let content = await readFile(typedPath, 'utf8');
  if (hasInit) {
    const initPath = resolve(packageDir, 'types/web-init.d.ts');
    let initContent = await readFile(initPath, 'utf8');
    if (deduplicate) {
      initContent = initContent.replace(
        "'./bin_packing_wasm_bg.wasm'",
        "'../bundler/bin_packing_wasm_bg.wasm'",
      );
    }
    content = `${content}\n\n${initContent}`;
  }
  const typesFileName = renameToCjs ? 'bin_packing_wasm.d.cts' : 'bin_packing_wasm.d.ts';
  await writeFile(resolve(outPath, typesFileName), content);
  if (renameToCjs) {
    // Drop the `.d.ts` wasm-pack wrote; we only ship `.d.cts` for the CJS target.
    await removeIfExists(resolve(outPath, 'bin_packing_wasm.d.ts'));
  }
}

// Inline wasm-bindgen `inline_js` snippets directly into the target glue so
// Node 18 CJS does not `require()` ESM `.js` files under `"type": "module"`,
// and browser/static hosts only need the loader and `.wasm` binary.
async function inlineSnippets(outDir, glueFile) {
  const outPath = resolve(packageDir, outDir);
  const snippetsDir = resolve(outPath, 'snippets');
  try {
    await stat(snippetsDir);
  } catch (error) {
    if (error.code === 'ENOENT') return;
    throw error;
  }

  const gluePath = resolve(outPath, glueFile);
  let contents = await readFile(gluePath, 'utf8');
  const pattern =
    /^(?:import\s*\{([^}]+)\}\s*from\s*['"](\.\/snippets\/[^'"]+)['"]|const\s*\{([^}]+)\}\s*=\s*require\((?:String\.raw)?[`'"](\.\/snippets\/[^`'"]+)[`'"]\));?\r?$/gm;
  const matches = [...contents.matchAll(pattern)];
  if (!matches.length) {
    throw new Error(`inlineSnippets: found ${snippetsDir} but no snippet imports in ${gluePath}`);
  }

  for (const match of matches) {
    const rawBindings = match[1] ?? match[3];
    const modulePath = match[2] ?? match[4];
    const snippet = await readFile(resolve(outPath, modulePath), 'utf8');
    const exported = [...snippet.matchAll(/\bexport\s+function\s+([A-Za-z_$][\w$]*)/g)].map(m => m[1]);
    if (!exported.length) {
      throw new Error(`inlineSnippets: no exported functions in ${modulePath}`);
    }
    const body = snippet.replace(/\bexport\s+(?=function\b)/g, '').trim();
    const bindings = rawBindings.replace(/\s+as\s+/g, ': ').trim();
    const inlined = `const { ${bindings} } = (() => {\n${body}\nreturn { ${exported.join(', ')} };\n})();`;
    contents = contents.replace(match[0], () => inlined);
  }

  if (contents.includes('./snippets/')) {
    throw new Error(`inlineSnippets: unreplaced snippet references remain in ${gluePath}`);
  }
  await writeFile(gluePath, contents);
  await rm(snippetsDir, { recursive: true, force: true });
}

async function renameJsToCjs(outDir) {
  const outPath = resolve(packageDir, outDir);
  const jsPath = resolve(outPath, 'bin_packing_wasm.js');
  const cjsPath = resolve(outPath, 'bin_packing_wasm.cjs');
  await rename(jsPath, cjsPath);

  // wasm-pack's nodejs `.js` file has a self-types directive pointing at
  // `./bin_packing_wasm.d.ts`. Our override writes `.d.cts` instead, so
  // patch the directive to match.
  const contents = await readFile(cjsPath, 'utf8');
  const patched = contents.replace(
    '/* @ts-self-types="./bin_packing_wasm.d.ts" */',
    '/* @ts-self-types="./bin_packing_wasm.d.cts" */',
  );
  if (patched === contents) {
    throw new Error(
      `renameJsToCjs: @ts-self-types patch had no effect in ${cjsPath} — wasm-pack output format may have changed`,
    );
  }
  await writeFile(cjsPath, patched);
}

// All three wasm-bindgen targets for a given variant share the exact same
// compiled `.wasm` binary. Point `web` and `nodejs` at `../bundler/` and
// remove the duplicate binaries so the package ships 5 `.wasm` files, not 15.
async function deduplicateWasm(outDir, targetFlag) {
  const outPath = resolve(packageDir, outDir);
  const fileName = targetFlag === 'nodejs' ? 'bin_packing_wasm.cjs' : 'bin_packing_wasm.js';
  const filePath = resolve(outPath, fileName);
  const contents = await readFile(filePath, 'utf8');
  const [from, to] =
    targetFlag === 'nodejs'
      ? ['`${__dirname}/bin_packing_wasm_bg.wasm`', '`${__dirname}/../bundler/bin_packing_wasm_bg.wasm`']
      : ["new URL('bin_packing_wasm_bg.wasm', import.meta.url)", "new URL('../bundler/bin_packing_wasm_bg.wasm', import.meta.url)"];
  const patched = contents.replace(from, to);
  if (patched === contents) {
    throw new Error(
      `deduplicateWasm: wasm path patch had no effect in ${filePath} — wasm-pack output format may have changed`,
    );
  }
  await writeFile(filePath, patched);
  await removeIfExists(resolve(outPath, 'bin_packing_wasm_bg.wasm'));
  await removeIfExists(resolve(outPath, 'bin_packing_wasm_bg.wasm.d.ts'));
}

async function main() {
  const args = process.argv.slice(2);
  if (args.length && (args.length !== 2 || args[0] !== '--target' || !targetFlavors.some(t => t.flag === args[1]))) {
    throw new Error('Usage: node scripts/build.mjs [--target bundler|web|nodejs]');
  }
  const targets = args.length ? targetFlavors.filter(t => t.flag === args[1]) : targetFlavors;
  const deduplicate = targets.length === targetFlavors.length;
  if (!args.length) await rm(resolve(packageDir, 'dist'), { recursive: true, force: true });

  for (const variant of variants) {
    for (const target of targets) {
      const outDir = `${variant.distPrefix}/${target.subdir}`;
      const shareBundlerWasm = deduplicate && target.flag !== 'bundler';
      await rm(resolve(packageDir, outDir), { recursive: true, force: true });
      console.log(`\n== ${variant.name}: wasm-pack build --target ${target.flag} ==`);
      await run(
        'wasm-pack',
        [
          'build',
          '--release',
          '--no-pack',
          ...(shareBundlerWasm ? ['--no-opt'] : []),
          '--target',
          target.flag,
          '--out-dir',
          outDir,
          '--out-name',
          'bin_packing_wasm',
          '--',
          '--no-default-features',
          '--features',
          variant.features.join(','),
        ],
        packageDir,
      );
      await dropPerTargetMetadata(outDir);
      await inlineSnippets(outDir, target.glueFile);
      await overrideTypes(outDir, target.hasInit, target.renameToCjs, variant.types, deduplicate);
      if (target.renameToCjs) {
        await renameJsToCjs(outDir);
      }
      if (shareBundlerWasm) {
        await deduplicateWasm(outDir, target.flag);
      }
    }
  }

  console.log('\nAll targets built. Output in dist/{bundler,web,nodejs} and dist/{one-d,two-d,three-d,irregular}/{bundler,web,nodejs}/.');
}

main().catch((error) => {
  console.error(error);
  process.exit(1);
});
