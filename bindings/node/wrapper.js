'use strict';

const native = require('./index.js');
const { isNumberObject } = require('node:util').types;

// Reject invalid numeric values before JSON can coerce them to null.
const requiredIntegers = new Set(['numerator', 'denominator', 'front_maximum', 'rear_maximum']);
const optionalIntegers = new Set(['maximum_weight_above', 'front_tare', 'rear_tare', 'seed']);
function safeInteger(value, nullable) {
  if (nullable && value === null) return;
  if (!Number.isSafeInteger(value) || value < 0) throw new Error('weights and loading limits must be nonnegative JavaScript safe integers');
}
function stringify(value) {
  // The replacer sees each value after getters and toJSON run. Use the
  // holder to validate array elements without reading the array twice.
  const depths = new WeakMap();
  const weights = new WeakMap();
  return JSON.stringify(value, function (field, item) {
    const depth = (depths.get(this) ?? -1) + 1;
    if (depth > 128) throw new Error('input exceeds the supported JSON nesting depth');
    if (requiredIntegers.has(field) || (item !== undefined && optionalIntegers.has(field))) {
      safeInteger(item, field === 'maximum_weight_above' || field === 'seed');
    }
    if (weights.has(this)) safeInteger(item, weights.get(this));
    if (typeof item === 'number' && !Number.isFinite(item)) throw new Error('all numeric input fields must be finite');
    if (item && typeof item === 'object') {
      if (isNumberObject(item)) throw new Error('numeric input fields must be finite primitive numbers');
      depths.set(item, depth);
      weights.delete(item);
    }
    if ((field === 'item_weights' || field === 'bin_max_weights') && item !== undefined) {
      if (!Array.isArray(item)) throw new Error('weights must be arrays of nonnegative JavaScript safe integers');
      weights.set(item, field === 'bin_max_weights');
    }
    return item;
  });
}
function solveExtended(name, problem, options, limits) {
  if (typeof native[name] !== 'function') throw new Error(`${name} is not available in this build`);
  const input = stringify(problem);
  const settings = stringify(options ?? {});
  return JSON.parse(limits === undefined
    ? native[name](input, settings)
    : native[name](input, settings, stringify(limits)));
}
function solve1dOptimized(problem, options) { return solveExtended('solve1DOptimized', problem, options); }
function solve2dOptimized(problem, options) { return solveExtended('solve2DOptimized', problem, options); }
function solve3dOptimized(problem, options) { return solveExtended('solve3DOptimized', problem, options); }
function solve2dStaged(problem, options) { return solveExtended('solve2DStaged', problem, options); }
function solve2dStagedOptimized(problem, options) { return solveExtended('solve2DStagedOptimized', problem, options); }
function solve3dLoading(problem, options) { return solveExtended('solve3DLoading', problem, options); }
function solve3dLoadingOptimized(problem, options) { return solveExtended('solve3DLoadingOptimized', problem, options); }
function solveIrregular(problem, options) { return solveExtended('solveIrregular', problem, options); }

function solve1d(problem, options) {
  if (!native.solve1D) throw new Error('solve1d is not available in this build (missing one-d feature)');
  return JSON.parse(native.solve1D(stringify(problem), stringify(options ?? {})));
}

function solve1dMinCost(problem, options) {
  if (!native.solve1DMinCost) throw new Error('solve1dMinCost is not available in this build (missing one-d feature)');
  return JSON.parse(native.solve1DMinCost(stringify(problem), stringify(options ?? {})));
}

function solve2d(problem, options) {
  if (!native.solve2D) throw new Error('solve2d is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2D(stringify(problem), stringify(options ?? {})));
}

function solve3d(problem, options) {
  if (!native.solve3D) throw new Error('solve3d is not available in this build (missing three-d feature)');
  return JSON.parse(native.solve3D(stringify(problem), stringify(options ?? {})));
}

function solve2dConstrained(problem, options) {
  if (!native.solve2DConstrained) throw new Error('solve2dConstrained is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DConstrained(stringify(problem), stringify(options ?? {})));
}

function solve3dConstrained(problem, options) {
  if (!native.solve3DConstrained) throw new Error('solve3dConstrained is not available in this build (missing three-d feature)');
  return JSON.parse(native.solve3DConstrained(stringify(problem), stringify(options ?? {})));
}

function solve2dAdaptive(problem, options) {
  if (!native.solve2DAdaptive) throw new Error('solve2dAdaptive is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DAdaptive(stringify(problem), stringify(options ?? {})));
}

function solve2dRestarted(problem, options) {
  if (!native.solve2DRestarted) throw new Error('solve2dRestarted is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DRestarted(stringify(problem), stringify(options ?? {})));
}

function solve2dRefined(problem, options) {
  if (!native.solve2DRefined) throw new Error('solve2dRefined is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DRefined(stringify(problem), stringify(options ?? {})));
}

function lowerBound2d(problem) {
  if (!native.lowerBound2D) throw new Error('lowerBound2d is not available in this build (missing two-d feature)');
  return JSON.parse(native.lowerBound2D(stringify(problem)));
}

function solve2dIndexed(problem, options) {
  return solveExtended('solve2DIndexed', problem, options);
}

function solve2dCandidates(problem, options, limits) {
  return solveExtended('solve2DCandidates', problem, options, limits ?? {});
}

function solve2dGridRefined(problem, options, limits) {
  return solveExtended('solve2DGridRefined', problem, options, limits ?? {});
}

module.exports = {
  solve2dIndexed, solve2dCandidates, solve2dGridRefined,
  solve1dOptimized, solve2dOptimized, solve3dOptimized, solve2dStaged, solve2dStagedOptimized,
  solve3dLoading, solve3dLoadingOptimized, solveIrregular,
  solve1dMinCost,
  solve2dConstrained,
  solve3dConstrained,
  solve2dAdaptive,
  solve2dRestarted,
  solve2dRefined,
  lowerBound2d,
  solve1d,
  solve2d,
  solve3d,
  solve1D: solve1d,
  solve2D: solve2d,
  solve3D: solve3d,
  version: native.version
};
