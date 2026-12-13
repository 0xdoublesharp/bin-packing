'use strict';

const { parseTriple } = require('@napi-rs/cli');
const { writeFileSync } = require('node:fs');
const { join } = require('node:path');
const { name, napi } = require('../package.json');

for (const target of napi.targets.map(parseTriple)) {
  const platform = target.platformArchABI;
  writeFileSync(join(__dirname, '..', 'npm', platform, 'README.md'),
    `# ${name}-${platform}\n\nInstall [${name}](https://www.npmjs.com/package/${name}) to select the native binary for your platform.\n`);
}
