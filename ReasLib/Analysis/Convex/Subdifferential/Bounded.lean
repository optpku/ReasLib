/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ReasLib.Analysis.Convex.Lipschitz
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Convex.Subdifferential.Existence
public import ReasLib.Analysis.Convex.SubdifferentialBounded
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.MergeRecovery.PrivateAccess

/-!
Compatibility interface for subdifferential bounds. The reusable results are provided by
`ReasLib.Analysis.Convex.SubdifferentialBounded`; the chosen bound structure and its
projections are provided by `ReasLib.Analysis.Convex.SubgradientNormBound`.
-/
