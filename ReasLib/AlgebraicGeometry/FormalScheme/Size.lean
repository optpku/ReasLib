/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import ReasLib.AlgebraicGeometry.FormalScheme.Basic

/-!
# Size of a formal scheme

The cardinal size of a formal scheme is `max(ℵ₀, κ₁, κ₂)`, where `κ₁` is the
cardinality of the set of formal affine opens and `κ₂` is the supremum of the
cardinalities of the section rings of those opens.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry
open scoped Cardinal

namespace AlgebraicGeometry.FormalScheme

end AlgebraicGeometry.FormalScheme
