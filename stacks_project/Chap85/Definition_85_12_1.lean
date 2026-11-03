/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap85.Definition_85_12_1_Cartesian
public import stacks_project.Chap85.Definition_85_12_1_Fiberwise
import ReasLib.CategoryTheory.Sites.Family.Simplicial.Cartesian
import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Quasicoherent
import ReasLib.CategoryTheory.Sites.Simplicial.CartesianHomology
import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.CartesianHomology
import StacksCheckRecall

/-!
# Definition 85.12.1

Cartesian sheaves, modules, and unbounded derived objects in both presentations
of a simplicial site are characterized by their canonical restriction comparisons.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor RingedSite

universe u v w

noncomputable section

section Covariant

open SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [instWeakSheafify : ∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [instLeftKan : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instMorphismDiagram : IsMorphismDiagram C J]
include instMorphismDiagram instWeakSheafify instLeftKan

/- Definition 85.12.1 (1), case A: sheaves of sets. -/

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

/- Definition 85.12.1 (1), case A: sheaves of abelian groups. -/

variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Definition 85.12.1 (3), case A: unbounded derived abelian sheaves. -/

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

/- Definition 85.12.1 (2), case A: modules over the total ring sheaf. -/

/- Definition 85.12.1 (4), case A: unbounded derived modules. -/

end Covariant

section Fiberwise

open Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [h_fiberwise : IsFiberwiseSite F J]
include h_fiberwise
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]

/- Definition 85.12.1 (1), case B: sheaves of sets. -/

variable [HasWeakSheafify (Grothendieck.topology F J) AddCommGrpCat.{w}]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Definition 85.12.1 (1), case B: sheaves of abelian groups. -/

variable [HasSheafify (Grothendieck.topology F J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Definition 85.12.1 (3), case B: unbounded derived abelian sheaves. -/

variable (O : Sheaf (topology F J) RingCat.{w})

variable [UnivLE.{max u v, w}]
variable [(topology F J).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [HasSheafify (topology F J) (Type w)]
variable [∀ n, ∀ P : (F.obj (op n))ᵒᵖ ⥤ Type w,
    (ι F (op n)).op.HasPointwiseRightKanExtension P]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (F.obj (op n))ᵒᵖ ⥤ Type w),
    ((F.map φ.op).toFunctor).op.HasPointwiseRightKanExtension P]

/- Definition 85.12.1 (2), case B: modules over the total ring sheaf. -/

/- Definition 85.12.1 (4), case B: unbounded derived modules. -/

end Fiberwise
