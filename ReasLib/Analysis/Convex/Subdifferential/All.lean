/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
public import ReasLib.Analysis.Convex.SubdifferentialAffine
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.SubdifferentialGradient
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Abs
public import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
public import ReasLib.Analysis.Convex.Subdifferential.Spectral
public import ReasLib.Analysis.Convex.Subdifferential.SupportContinuous
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Convex.Subdifferential.Within.Defs
public import ReasLib.Analysis.Convex.Subdifferential.Within.Existence
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProductExistence
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

/-!
# Subdifferential calculus

This module gathers algebraic, continuous-dual, and inner-product
subdifferentials, including versions for supporting inequalities relative
to a set. It exports existence and boundedness results, links with gradients,
directional derivatives and Lipschitz continuity, and calculus for sums
and affine maps. It also exports subgradient formulas for absolute value
and spectral functions, plus closed-graph results for support on a fixed set.
-/
