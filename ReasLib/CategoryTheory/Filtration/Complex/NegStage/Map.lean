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

public import ReasLib.CategoryTheory.Filtration.Complex.NegStage

/-! # Naturality of the maps from negative stages -/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered

namespace CategoryTheory.FilteredComplex.NegStage

open Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {K L : FilteredComplex C}

@[simp]
lemma map_app (f : K ⟶ L) (n : ℕ) :
    (functor.map f).app n = Stage.map f (-(n : ℤ)) := rfl

/-- The comparison between the tower of negative stages and the underlying
complex is natural in filtered morphisms. -/
@[reassoc (attr := simp)]
lemma map_toUnderlying (f : K ⟶ L) :
    functor.map f ≫ toUnderlying L =
      toUnderlying K ≫ (Functor.const ℕ).map (underlyingMap f) := by
  apply NatTrans.ext
  funext n
  exact Stage.map_comp_inclusion f _

end CategoryTheory.FilteredComplex.NegStage
