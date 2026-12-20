/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Limits.ColimitCocone.Discrete.Iso
public import ReasLib.CategoryTheory.Limits.Sequential

@[expose] public section

/-!
# Telescope Maps on Explicit Coproduct Cocones

This leaf formulates the telescope endomorphism of a sequential diagram on a
supplied coproduct `ColimitCocone`. General maps between explicit colimit cocones
are provided by `Limits.ColimitCocone`; this leaf retains the discrete-coproduct
computations and telescope-specific naturality API.
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Limits.Sequential.CoproductCocone

variable {C : Type u} [Category.{v} C]

/-- The `n`th inclusion into an explicitly supplied coproduct cocone. -/
def inclusion {K : ℕ ⥤ C} (P : ColimitCocone (Discrete.functor K.obj)) (n : ℕ) :
    K.obj n ⟶ P.cocone.pt :=
  P.cocone.ι.app ⟨n⟩

/-- The morphism out of an explicit coproduct cocone determined by its family of legs. -/
def desc {K : ℕ ⥤ C} (P : ColimitCocone (Discrete.functor K.obj)) {X : C}
    (f : ∀ n : ℕ, K.obj n ⟶ X) : P.cocone.pt ⟶ X :=
  P.isColimit.desc (Cofan.mk X f)

section

variable [Preadditive C]

/-- Stacks 090Z: the telescope endomorphism on an explicitly supplied coproduct cocone. -/
@[stacks 090Z]
def telescopeMap (K : ℕ ⥤ C) (P : ColimitCocone (Discrete.functor K.obj)) :
    P.cocone.pt ⟶ P.cocone.pt :=
  desc P fun n ↦
    inclusion P n - K.map (homOfLE (Nat.le_succ n)) ≫ inclusion P (n + 1)

end

section

variable [Preadditive C]

end

end CategoryTheory.Limits.Sequential.CoproductCocone
