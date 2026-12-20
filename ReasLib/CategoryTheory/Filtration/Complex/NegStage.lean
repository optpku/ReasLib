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

public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Stage.Naturality

/-! # Negative stages of a filtered cochain complex -/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered

namespace CategoryTheory.FilteredComplex.NegStage

open Limits Opposite

variable {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The sequence of negative cutoffs, starting at zero. -/
def indices : ℕ ⥤ ℤᵒᵖ where
  obj n := op (-(n : ℤ))
  map f := opHomOfLE (Int.neg_le_neg (Int.ofNat_le.mpr (leOfHom f)))

/-- The sequential diagram of negative stages, functorial in the filtered complex. -/
@[stacks 0D8Z]
noncomputable def functor : FilteredComplex C ⥤ ℕ ⥤ CochainComplex C ℤ :=
  (indices ⋙ Stage.diagram).flip

@[simp]
lemma obj_obj (K : FilteredComplex C) (n : ℕ) :
    (functor.obj K).obj n = Stage.complex K (-(n : ℤ)) := rfl

@[simp]
lemma obj_map (K : FilteredComplex C) {m n : ℕ} (f : m ⟶ n) :
    (functor.obj K).map f =
      Stage.comparison K (Int.neg_le_neg (Int.ofNat_le.mpr (leOfHom f))) := rfl

/-- Each diagram maps to the constant diagram at the underlying complex. -/
@[stacks 0D8Z]
noncomputable def toUnderlying (K : FilteredComplex C) :
    functor.obj K ⟶ (Functor.const ℕ).obj (underlying K) where
  app n := Stage.inclusion K (-(n : ℤ))
  naturality _ _ f :=
    (Stage.comparison_comp_inclusion K
      (Int.neg_le_neg (Int.ofNat_le.mpr (leOfHom f)))).trans (Category.comp_id _).symm

@[simp]
lemma toUnderlying_app (K : FilteredComplex C) (n : ℕ) :
    (toUnderlying K).app n = Stage.inclusion K (-(n : ℤ)) := rfl

end CategoryTheory.FilteredComplex.NegStage
