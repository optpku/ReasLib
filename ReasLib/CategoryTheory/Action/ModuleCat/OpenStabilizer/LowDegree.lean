/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Cohomology
public import Mathlib.RepresentationTheory.Invariants

/-!
# Degree-zero continuous cohomology

Evaluation at the unit identifies degree-zero continuous cohomology with invariant vectors.
-/

@[expose] public section

noncomputable section

open CategoryTheory Abelian

universe u

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

variable {R G : Type u} [CommRing R] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat
