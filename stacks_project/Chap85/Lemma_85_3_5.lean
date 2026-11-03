/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
import StacksCheckRecall
public import stacks_project.Chap85.Lemma_85_3_5_Stage
public import stacks_project.Chap85.Lemma_85_3_5_Coproduct
public import stacks_project.Chap85.Lemma_85_3_5_Fiber

/-!
# Lemma 85.3.5

In Situation 85.3.3 the degree-`n` inclusion `C_n ⥤ C_total`, `U ↦ U`, is continuous
and cocontinuous. The associated morphism of topoi `g_n : Sh(C_n) ⟶ Sh(C_total)` has
inverse image given by restriction `F ↦ F_n`, that inverse image admits a left adjoint
`g^{Sh}_{n!}` whose restriction to `C_m` is `∐_{φ : n ⟶ m} f_φ⁻¹ G` and which preserves
finite connected limits, and on abelian sheaves the corresponding `g_{n!}` exists,
restricts to `⊕_{φ : n ⟶ m} f_φ⁻¹ G`, and is exact. The same clauses hold in case A
(morphisms of sites) and case B (cocontinuous functors with property P).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u v w

variable (n : SimplexCategory)

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

/- Lemma 85.3.5. Stage inclusions, restriction, and lower shriek in both simplicial-site presentations. -/

variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

end CategoryTheory.SimplicialSites

namespace CategoryTheory.Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [IsFiberwiseSite F J]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w, (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [HasWeakSheafify (topology F J) AddCommGrpCat.{w}]
variable [HasSheafify (topology F J) AddCommGrpCat.{w}]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w},
    (ι F (op n)).op.HasLeftKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

end CategoryTheory.Grothendieck
