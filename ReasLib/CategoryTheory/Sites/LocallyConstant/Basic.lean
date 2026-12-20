/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Locally constant sheaves on a site

This leaf owns the site-theoretic notion of a locally constant sheaf, its
explicit constant-model interface, and the comparison between a constant sheaf
and its restriction to a slice site.
-/

@[expose] public section

universe u v w w'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

namespace Sheaf

section LocallyConstant

variable {D : Type w} [Category.{w'} D]
variable [HasWeakSheafify J D]
variable [∀ U : C, HasWeakSheafify (J.over U) D]

/-- A sheaf is locally constant with models satisfying `P` when every slice site admits a
covering by restrictions isomorphic to constant sheaves whose values satisfy `P`. -/
class IsLocallyConstantWith (P : D → Prop) (F : Sheaf J D) : Prop where
  /-- Every object admits a covering by constant models satisfying `P`. -/
  existsConstantCover (U : C) :
    ∃ (I : Type (max u v)) (X : I → Over U), (J.over U).CoversTop X ∧
      ∀ i : I, ∃ E : D, P E ∧
        Nonempty (F.over (X i).left ≅ (constantSheaf (J.over (X i).left) D).obj E)

/-- A sheaf is locally constant when every slice site admits a covering by restrictions
isomorphic to constant sheaves. -/
abbrev IsLocallyConstant (F : Sheaf J D) : Prop :=
  IsLocallyConstantWith (J := J) (fun _ ↦ True) F

namespace IsLocallyConstant

end IsLocallyConstant

/-- The constant presheaf on `Over U` is naturally isomorphic to the pullback of the constant
presheaf on `C`. -/
noncomputable def constantPresheafOverIso (U : C) (E : D) :
    (Functor.const (Over U)ᵒᵖ).obj E ≅
      (Over.forget U).op ⋙ (Functor.const Cᵒᵖ).obj E :=
  Iso.refl _

/-- The whiskered sheafification unit compares the constant presheaf on a slice site with the
restriction of the ambient constant sheaf. -/
noncomputable def constant_presheaf_over_comparison (U : C) (E : D) :
    ((Functor.const (Over U)ᵒᵖ).obj E) ⟶ (((constantSheaf J D).obj E).over U).obj :=
  Functor.whiskerLeft (Over.forget U).op (toSheafify J ((Functor.const Cᵒᵖ).obj E))

end LocallyConstant

end Sheaf

end CategoryTheory
