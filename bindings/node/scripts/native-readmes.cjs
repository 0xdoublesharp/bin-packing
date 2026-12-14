'use strict';

const { parseTriple } = require('@napi-rs/cli');
const { copyFileSync, writeFileSync } = require('node:fs');
const { join } = require('node:path');
const { name, napi } = require('../package.json');

for (const target of napi.targets.map(parseTriple)) {
  const platform = target.platformArchABI;
  const dir = join(__dirname, '..', 'npm', platform);
  copyFileSync(join(__dirname, '..', 'LICENSE'), join(dir, 'LICENSE'));
  writeFileSync(join(dir, 'README.md'),
    `# ${name}-${platform}

Native Bin Packing binary for ${platform}. Install [${name}](https://www.npmjs.com/package/${name})
with optional dependencies enabled. npm selects the matching binary automatically.

\`\`\`sh
npm install ${name}
\`\`\`
`);
}
