/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.Cartesian
public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import stacks_project.Chap85.Definition_85_14_1_Ringed
public import stacks_project.Chap85.Lemma_85_3_5_Stage

/-!
# Stage restriction and simplex-operator comparisons on C_total

Restriction `F ↦ F_n` along `ofStage`, the direct-image comparison
`F_m ⟶ (u_φ)_* F_n`, and its mate `F(φ) : f_φ⁻¹ F_m ⟶ F_n`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open Functor

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsSiteDiagram C J]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

end CategoryTheory.SimplicialSites
