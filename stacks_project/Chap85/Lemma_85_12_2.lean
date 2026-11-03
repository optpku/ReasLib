/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Simplicial.Coface
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.Coface
public import ReasLib.CategoryTheory.Sites.Grothendieck.Coface
public import ReasLib.AlgebraicGeometry.RingedSite.Simplicial.FiberCoface
import StacksCheckRecall

/-!
# Lemma 85.12.2

In both presentations of a simplicial site, cartesianness of sheaves and unbounded
derived objects is detected by the canonical comparisons along coface operators.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite RingedSite

noncomputable section

universe u v w

section Covariant

open SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [instWeakSheafify : ∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [instLeftKan : ∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [instMorphismDiagram : IsMorphismDiagram C J]
include instMorphismDiagram instWeakSheafify instLeftKan

/- Lemma 85.12.2 (1), case A: sheaves of sets. -/

variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

/- Lemma 85.12.2 (2), case A: sheaves of abelian groups. -/

variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Lemma 85.12.2 (3), case A: unbounded derived abelian sheaves. -/

variable [∀ n, ((J n).toGrothendieck).HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable [∀ n, HasSheafify ((J n).toGrothendieck) (Type w)]

/- Lemma 85.12.2 (4), case A: modules over the total ring sheaf. -/

/- Lemma 85.12.2 (5), case A: unbounded derived modules. -/

end Covariant

section Fiberwise

open Grothendieck

variable (F : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (F.obj n))
variable [h_fiberwise : IsFiberwiseSite F J]
include h_fiberwise
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology F J) (Type w)]

/- Lemma 85.12.2 (6), case B: sheaves of sets. -/

variable [HasWeakSheafify (Grothendieck.topology F J) AddCommGrpCat.{w}]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Lemma 85.12.2 (7), case B: sheaves of abelian groups. -/

variable [HasSheafify (Grothendieck.topology F J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]

/- Lemma 85.12.2 (8), case B: unbounded derived abelian sheaves. -/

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

/- Lemma 85.12.2 (9), case B: modules over the total ring sheaf. -/

/- Lemma 85.12.2 (10), case B: unbounded derived modules. -/

end Fiberwise
