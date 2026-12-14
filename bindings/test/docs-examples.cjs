'use strict';

const assert = require('node:assert/strict');

function exercise(api) {
  {
    const { solution, stock_indices, demand_indices } = api.solve2dIndexed({
      sheets: [{ name: 'Birch', width: 1209, height: 600, kerf: 3 }],
      demands: [{ name: 'Panel', width: 300, height: 600, quantity: 4, can_rotate: false }]
    }, { algorithm: 'guillotine' });
    assert.equal(solution.sheet_count, 1);
    assert.deepEqual(solution.unplaced, []);
    assert.deepEqual(stock_indices, [0]);
    assert.deepEqual(demand_indices, [[0, 0, 0, 0]]);
  }
  {
    const binPacking = api;

    const cutList = binPacking.solve1d(
      {
        stock: [{ name: 'bar', length: 100, kerf: 1, available: 5 }],
        demands: [
          { name: 'A', length: 45, quantity: 2 },
          { name: 'B', length: 30, quantity: 2 }
        ]
      },
      { algorithm: 'auto', seed: 7 }
    );


    const layout = binPacking.solve2d(
      {
        sheets: [{ name: 'plywood', width: 96, height: 48, kerf: 2 }],
        demands: [
          { name: 'panel', width: 24, height: 18, quantity: 4, can_rotate: true }
        ]
      },
      { algorithm: 'auto', guillotine_required: true, beam_width: 12 }
    );


    const packing = binPacking.solve3d(
      {
        bins: [{ name: 'pallet', width: 120, height: 100, depth: 80 }],
        demands: [
          { name: 'carton-a', width: 30, height: 25, depth: 20, quantity: 6 },
          { name: 'carton-b', width: 20, height: 15, depth: 10, quantity: 8 }
        ]
      },
      { algorithm: 'auto', seed: 42 }
    );

    assert.equal(cutList.unplaced.length, 0);
    assert.equal(layout.unplaced.length, 0);
    assert.equal(layout.guillotine, true);
    assert.equal(packing.unplaced.length, 0);
    assert.equal(packing.layouts.flatMap(bin => bin.placements).length, 14);
  }
  {
    const { solve2dRestarted, solve2dRefined } = api;

    const job = {
      sheets: [{ name: 'stock', width: 4, height: 4 }],
      demands: [[3, 1], [2, 2], [3, 2]].map(([width, height], i) => ({
        name: `part${i}`, width, height, quantity: 1, can_rotate: false
      }))
    };
    const options = { solver: { guillotine_required: true }, max_candidates: 2 };
    const restarted = solve2dRestarted(job, options);
    const refined = solve2dRefined(job, options);

    assert.equal(restarted.solution.sheet_count, 2);
    assert.equal(restarted.lower_bound, 1);
    assert.equal(refined.solution.sheet_count, 2);
    assert.equal(refined.lower_bound, 2);
    assert.equal(refined.count_optimal, true);
  }
  {
    const { solve1d, solve2d, solve3d } = api;

    // 1D cutting stock
    const cuts = solve1d(
      {
        stock: [{ name: 'bar', length: 100 }],
        demands: [
          { name: 'A', length: 45, quantity: 2 },
          { name: 'B', length: 30, quantity: 2 },
        ],
      },
      { algorithm: 'auto' },
    );

    // 2D sheet packing
    const sheets = solve2d(
      {
        sheets: [{ name: 'plywood', width: 96, height: 48, kerf: 2 }],
        demands: [
          { name: 'panel', width: 24, height: 18, quantity: 4, can_rotate: true },
        ],
      },
      { algorithm: 'auto', guillotine_required: true, min_usable_side: 12 },
    );

    // 3D box packing
    const bins = solve3d(
      {
        bins: [{ name: 'crate', width: 60, height: 40, depth: 30 }],
        demands: [
          { name: 'box_a', width: 10, height: 10, depth: 10, quantity: 3 },
          { name: 'box_b', width: 8, height: 6, depth: 5, quantity: 2 },
        ],
      },
      { algorithm: 'auto' },
    );
    assert.equal(cuts.unplaced.length, 0);
    assert.equal(sheets.unplaced.length, 0);
    assert.equal(bins.unplaced.length, 0);
  }
  {
    const { lowerBound2d, solve2dRestarted, solve2dRefined } =
      api;

    const order = {
      sheets: [{ name: 'stock', width: 4, height: 4 }],
      demands: [
        { name: 'A', width: 3, height: 1, quantity: 1, can_rotate: false },
        { name: 'B', width: 2, height: 2, quantity: 1, can_rotate: false },
        { name: 'C', width: 3, height: 2, quantity: 1, can_rotate: false },
      ],
    };
    const options = { solver: { guillotine_required: true }, max_candidates: 3 };
    const restarted = solve2dRestarted(order, options);
    const refined = solve2dRefined(order, options);

    assert.equal(lowerBound2d(order), 1);
    assert.equal(restarted.solution.sheet_count, 2);
    assert.equal(restarted.count_optimal, false);
    assert.equal(refined.solution.sheet_count, 2);
    assert.equal(refined.lower_bound, 2);
    assert.equal(refined.count_optimal, true);
  }
  {
    const { solve1d, version } = api;
    const problem = {
      stock: [{ name: 'bar', length: 10 }],
      demands: [{ name: 'rail', length: 5, quantity: 2 }],
    };
    const solution = solve1d(problem, { algorithm: 'first_fit_decreasing' });
    assert.equal(solution.stock_count, 1);
    assert.match(version(), /^\d+\.\d+\.\d+$/);
  }
  {
    const { solve1d } = api;
    const problem = {
      stock: [{ name: 'bar', length: 10, kerf: 1 }],
      demands: [{ name: 'rail', length: 4, quantity: 2 }],
    };
    const solution = solve1d(problem, { algorithm: 'first_fit_decreasing' });
    assert.equal(solution.stock_count, 1);
  }
  {
    const { solve2dOptimized } = api;
    const result = solve2dOptimized({
      packing: { problem: {
        sheets: [{ name: 'sheet', width: 10, height: 1, quantity: 1 }],
        demands: [
          { name: 'same', width: 6, height: 1, quantity: 1, can_rotate: false },
          { name: 'same', width: 5, height: 1, quantity: 2, can_rotate: false },
        ],
      } },
      profits: [100, 1],
    }, { objective: 'knapsack', max_evaluations: 32, packing_max_states: 64 });
    assert.deepEqual(result.report.selected_quantities, [1, 0]);
    assert.equal(result.report.total_profit, 100);
    assert.equal(result.report.complete, false);
  }
  {
    const { solve2dStaged } = api;
    const result = solve2dStaged({
      packing: { problem: {
        sheets: [{ name: 'sheet', width: 10, height: 10 }],
        demands: [{ name: 'panel', width: 5, height: 10, quantity: 2, can_rotate: false }],
      } },
      rules: { max_stages: 1, first_axis: 'vertical', cut_type: 'exact' },
    }, { max_states: 64 });
    assert.equal(result.solution.sheet_count, 1);
    assert.deepEqual(result.unplaced_quantities, [0]);
    assert.equal(result.trees.length, 1);
  }
  {
    const { solve3dLoading } = api;
    const result = solve3dLoading({
      packing: {
        problem: {
          bins: [{ name: 'carton', width: 2, height: 9, depth: 2, quantity: 1 }],
          demands: [{ name: 'nested', width: 2, height: 6, depth: 2, quantity: 2, allowed_rotations: 1 }],
        },
        item_weights: [3],
        bin_max_weights: [6],
      },
      item_rules: [{ stackability_id: 7, nesting_height: 3, maximum_stackability: 2 }],
    }, { max_states: 64 });
    assert.equal(result.bin_count, 1);
    assert.equal(result.layouts[0].stacks[0].height, 9);
    assert.equal(result.layouts[0].payload, 6);
  }
  {
    const { solveIrregular } = api;
    const circle = radius => ({ components: [{
      exterior: { kind: 'circle', center: { x: 0, y: 0 }, radius },
    }] });
    const result = solveIrregular({
      bins: [{ name: 'round-stock', shape: circle(5), quantity: 1 }],
      demands: [{ name: 'disc', shape: circle(2), quantity: 1 }],
    }, { max_states: 64 });
    assert.equal(result.feasible, true);
    assert.deepEqual(result.unplaced_quantities, [0]);
    assert.equal(result.layouts[0].placements[0].demand_index, 0);
  }
}

for (const backend of process.argv.slice(2).length ? process.argv.slice(2) : ['native', 'wasm']) {
  assert.ok(['native', 'wasm'].includes(backend));
  exercise(backend === 'native' ? require('../node') : require('../wasm/dist/nodejs/bin_packing_wasm.cjs'));
  console.log(backend, 'public examples passed');
}
