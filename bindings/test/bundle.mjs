import { execFileSync } from 'node:child_process';
import { writeFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { join } from 'node:path';

// Import only named functions. Namespace imports can hide a tree-shaken initializer.
export async function bundle(cwd, source) {
  const webpack = createRequire(import.meta.url)(process.env.WEBPACK_PATH);
  const output = join(cwd, 'bundle-dist');
  writeFileSync(join(cwd, 'bundle-test.mjs'), source);
  await new Promise((resolve, reject) => {
    webpack({
      context: cwd, mode: 'production', target: 'node', entry: './bundle-test.mjs',
      experiments: { asyncWebAssembly: true },
      optimization: { minimize: false },
      output: { path: output, filename: 'bundle.cjs' },
    }, (error, stats) => {
      if (error) return reject(error);
      if (stats.hasErrors()) return reject(new Error(stats.toString({all:false, errors:true})));
      resolve();
    });
  });
  execFileSync(process.execPath, ['--unhandled-rejections=strict', join(output, 'bundle.cjs')],
    { cwd, stdio: 'inherit' });
  console.log('Production webpack imports passed');
}
