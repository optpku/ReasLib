/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import ReasLib.Analysis.Real.FiniteSum
import ReasLib.MeasureTheory.Measure.FinsetSup
import ReasLib.Probability.Concentration.Chernoff
import ReasLib.Probability.Concentration.ExpectedMaximum
import ReasLib.Probability.Moments.MGF

/-!
# Measure-theoretic bounds for statistical learning

This module collects Chernoff bounds from moment-generating functions, the
layer-cake formula for nonnegative random variables, and bounds on the
tails and expectations of finite maxima.
-/
