# bin-packing

Run [check-quality.sh](scripts/check-quality.sh). For feature gates use [check-features.sh](scripts/check-features.sh), for Node or WASM use [check-bindings.sh](scripts/check-bindings.sh).
With `.scratch.json`, edit the checkout and run disposable commands through `python3 scripts/scratch.py run`. The mirror is overwritten.
Keep geometry in `two_d::geometry` and machine schedules in the separate `cut-planning` library. Use `solve_2d_indexed` for repeated labels.
Keep versions out of Markdown. Release notes are the changelog.
