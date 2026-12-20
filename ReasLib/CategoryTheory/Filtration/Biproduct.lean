/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Object
public import ReasLib.CategoryTheory.Filtration.Preadditive

/-! # Direct sums of decreasing families of subobjects -/

@[expose] public section

namespace CategoryTheory.DecreasingFiltration

open Limits Opposite

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasBinaryBiproducts C] {X Y : C}

/-- The direct sum of two decreasing families of subobjects. -/
noncomputable def biprod (F : DecreasingFiltration X) (G : DecreasingFiltration Y) :
    DecreasingFiltration (X ⊞ Y : C) :=
  (FilteredObject.biprodObj F.toFilteredObject G.toFilteredObject).filtration.toDecreasing

lemma biprod_stage (F : DecreasingFiltration X) (G : DecreasingFiltration Y) (p : ℤ) :
    (F.biprod G).stage p = Subobject.mk (Limits.biprod.map (F.stage p).arrow (G.stage p).arrow) :=
  rfl

end CategoryTheory.DecreasingFiltration
