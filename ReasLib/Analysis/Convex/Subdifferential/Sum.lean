/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.Convex.DirectionalDerivative
public import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.Subdifferential.Basic
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.Sublinear

/-!
# Subdifferential sum rules

This module re-exports the algebraic and continuous-dual subdifferential interfaces and
the sum rules for convex functions, including conditions under which the subdifferential
of a sum equals the Minkowski sum of the individual subdifferentials. Its public imports
also provide directional derivative, sublinear function, and partial infimum results.
-/

/- Compatibility interface: mathematical declarations are provided by the canonical module. -/
