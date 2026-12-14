# Publishing

A stable `vMAJOR.MINOR.PATCH` tag on the verified commit publishes to npm, crates.io and GitHub. A manual run of [ci.yml](../.github/workflows/ci.yml) on an existing tag also publishes. Both registries require OIDC trusted publishing for this repository and workflow.

## Confirm the existing trusted publishers

Use **GitHub Actions** with owner `0xdoublesharp`, repository `bin-packing`,
workflow filename `ci.yml` and a blank environment. The release job requests
`id-token: write`. Keep registry tokens out of repository secrets.

* On [crates.io](https://crates.io/docs/trusted-publishing), open
  **bin-packing → Settings → Trusted Publishing** as a crate owner.
* On [npm](https://docs.npmjs.com/trusted-publishers/), open **Packages →
  each package → Settings → Trusted publishing**. Confirm direct
  `npm publish` access for `@0xdoublesharp/bin-packing`, its `-wasm`
  package and each of its six native packages. Their suffixes are
  `-darwin-arm64`, `-darwin-x64`, `-linux-arm64-gnu`, `-linux-x64-gnu`,
  `-win32-arm64-msvc` and `-win32-x64-msvc`. Keep working entries.
  New entries expire without a successful publish within two days.

## Release order

Before tagging, refresh both tracked figures with `python3 -B scripts/release_graphics.py --refresh` on the measurement host. Keep raw results outside Git. Confirm the tag, exact native dependencies, registry versions and docs.rs build after publishing.
Wait for the new crate to resolve from crates.io and the GitHub tag to
be available before rehearsing Cut Planning.

A partial publish can leave immutable versions in one registry. Check which artifacts exist before retrying. Recover only missing uploads from the same verified build. Correct a published artifact in a new version.
