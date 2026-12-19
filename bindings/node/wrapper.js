'use strict';

const native = require('./index.js');
const { isNumberObject } = require('node:util').types;

// Reject invalid numeric values before JSON can coerce them to null.
const requiredIntegers = new Set(['numerator', 'denominator', 'front_maximum', 'rear_maximum']);
const optionalIntegers = new Set(['maximum_weight_above', 'front_tare', 'rear_tare', 'seed']);
function safeInteger(value, nullable, message) {
  if (nullable && value === null) return;
  if (!Number.isSafeInteger(value) || value < 0) throw new Error(message);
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
      safeInteger(
        item,
        field === 'maximum_weight_above' || field === 'seed',
        field === 'seed'
          ? 'seed must be a nonnegative JavaScript safe integer'
          : 'weights and loading limits must be nonnegative JavaScript safe integers',
      );
    }
    if (weights.has(this)) {
      safeInteger(
        item,
        weights.get(this),
        'weights and loading limits must be nonnegative JavaScript safe integers',
      );
    }
    if (typeof item === 'number' && !Number.isFinite(item)) throw new Error('all numeric input fields must be finite');
    if (item && typeof item === 'object') {
      if (isNumberObject(item) || (!Array.isArray(item) && (field === 'available' || field === 'quantity'))) {
        throw new Error('numeric input fields must be finite primitive numbers');
      }
      depths.set(item, depth);
      weights.delete(item);
    }
    if ((field === 'available' || field === 'quantity') && item !== undefined && item !== null) {
      safeInteger(item, false, `${field} must be a nonnegative JavaScript safe integer`);
    }
    if ((field === 'item_weights' || field === 'bin_max_weights') && item !== undefined) {
      if (!Array.isArray(item)) throw new Error('weights must be arrays of nonnegative JavaScript safe integers');
      weights.set(item, field === 'bin_max_weights');
    }
    return item;
  });
}
function stringifyField(value, field) {
  const serialized = stringify(value);
  if (typeof serialized !== 'string') {
    throw new Error(
      `failed to decode \`${field}\`: input must be JSON-serializable with finite numbers and safe integer loading limits`,
    );
  }
  return serialized;
}
function stringifyProblem(problem) {
  if (problem === undefined || problem === null) throw new Error('`problem` is required');
  return stringifyField(problem, 'problem');
}
function stringifyOptional(value, field) {
  if (value === undefined || value === null) return '{}';
  return stringifyField(value, field);
}
function solveExtended(publicName, nativeName, problem, options, limits, hasLimits = false) {
  if (typeof native[nativeName] !== 'function') throw new Error(`${publicName} is not available in this build`);
  const input = stringifyProblem(problem);
  const settings = stringifyOptional(options, 'options');
  return JSON.parse(hasLimits
    ? native[nativeName](input, settings, stringifyOptional(limits, 'limits'))
    : native[nativeName](input, settings));
}
function solve1dOptimized(problem, options) { return solveExtended('solve1dOptimized', 'solve1DOptimized', problem, options); }
function solve2dOptimized(problem, options) { return solveExtended('solve2dOptimized', 'solve2DOptimized', problem, options); }
function solve3dOptimized(problem, options) { return solveExtended('solve3dOptimized', 'solve3DOptimized', problem, options); }
function solve2dStaged(problem, options) { return solveExtended('solve2dStaged', 'solve2DStaged', problem, options); }
function solve2dStagedOptimized(problem, options) { return solveExtended('solve2dStagedOptimized', 'solve2DStagedOptimized', problem, options); }
function solve3dLoading(problem, options) { return solveExtended('solve3dLoading', 'solve3DLoading', problem, options); }
function solve3dLoadingOptimized(problem, options) { return solveExtended('solve3dLoadingOptimized', 'solve3DLoadingOptimized', problem, options); }
function solveIrregular(problem, options) { return solveExtended('solveIrregular', 'solveIrregular', problem, options); }

function solve1d(problem, options) {
  if (!native.solve1D) throw new Error('solve1d is not available in this build (missing one-d feature)');
  return JSON.parse(native.solve1D(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve1dMinCost(problem, options) {
  if (!native.solve1DMinCost) throw new Error('solve1dMinCost is not available in this build (missing one-d feature)');
  return JSON.parse(native.solve1DMinCost(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve2d(problem, options) {
  if (!native.solve2D) throw new Error('solve2d is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2D(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve3d(problem, options) {
  if (!native.solve3D) throw new Error('solve3d is not available in this build (missing three-d feature)');
  return JSON.parse(native.solve3D(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve2dConstrained(problem, options) {
  if (!native.solve2DConstrained) throw new Error('solve2dConstrained is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DConstrained(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve3dConstrained(problem, options) {
  if (!native.solve3DConstrained) throw new Error('solve3dConstrained is not available in this build (missing three-d feature)');
  return JSON.parse(native.solve3DConstrained(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve2dAdaptive(problem, options) {
  if (!native.solve2DAdaptive) throw new Error('solve2dAdaptive is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DAdaptive(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve2dRestarted(problem, options) {
  if (!native.solve2DRestarted) throw new Error('solve2dRestarted is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DRestarted(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function solve2dRefined(problem, options) {
  if (!native.solve2DRefined) throw new Error('solve2dRefined is not available in this build (missing two-d feature)');
  return JSON.parse(native.solve2DRefined(stringifyProblem(problem), stringifyOptional(options, 'options')));
}

function lowerBound2d(problem) {
  if (!native.lowerBound2D) throw new Error('lowerBound2d is not available in this build (missing two-d feature)');
  return JSON.parse(native.lowerBound2D(stringifyProblem(problem)));
}

function solve2dIndexed(problem, options) {
  return solveExtended('solve2dIndexed', 'solve2DIndexed', problem, options);
}

function solve2dCandidates(problem, options, limits) {
  return solveExtended('solve2dCandidates', 'solve2DCandidates', problem, options, limits, true);
}

function solve2dGridRefined(problem, options, limits) {
  return solveExtended('solve2dGridRefined', 'solve2DGridRefined', problem, options, limits, true);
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
