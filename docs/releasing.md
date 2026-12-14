# Publishing

Pushing a stable `vMAJOR.MINOR.PATCH` tag or running [CI](../.github/workflows/ci.yml)
manually on an existing tag publishes to npm, crates.io, and GitHub.

## Trusted publishing

Both registries use GitHub Actions OIDC for `0xdoublesharp/bin-packing`,
workflow `ci.yml`, blank environment. The release job needs `id-token: write`.
Keep registry tokens out of repository secrets.

- [crates.io](https://crates.io/docs/trusted-publishing) owners can check
  **bin-packing → Settings → Trusted Publishing**.
- On [npm](https://docs.npmjs.com/trusted-publishers/), check **Packages →
  package → Settings → Trusted publishing** for direct `npm publish` access.
  Check `@0xdoublesharp/bin-packing`, `-wasm`, and all six native suffixes
  (`-darwin-arm64`, `-darwin-x64`, `-linux-arm64-gnu`, `-linux-x64-gnu`,
  `-win32-arm64-msvc`, `-win32-x64-msvc`). Keep working entries. New entries
  expire after two days without a successful publish.

## Release order

Before tagging the verified commit, update the coverage snapshot and run
`python3 -B scripts/release_graphics.py --refresh` on the measurement host.
Keep raw results outside Git.

Verify the tag, exact native dependencies, registry versions, and docs.rs.
Wait for the crate and tag before rehearsing Cut Planning. After a partial
release, retry only missing uploads from the same build. Corrections to
published artifacts require a new version.
