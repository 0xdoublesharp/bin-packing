# Publishing

A stable `vMAJOR.MINOR.PATCH` tag on the verified commit publishes to npm, crates.io and GitHub. A manual run of [ci.yml](../.github/workflows/ci.yml) on an existing tag also publishes. Both registries require OIDC trusted publishing for this repository and workflow.

Before tagging, refresh both tracked figures with `python3 -B scripts/release_graphics.py --refresh` on the measurement host. Keep raw results outside Git. Confirm the tag, exact native dependencies, registry versions and docs.rs build after publishing.

A partial publish can leave immutable versions in one registry. Check which artifacts exist before retrying. Recover only missing uploads from the same verified build. Correct a published artifact in a new version.
