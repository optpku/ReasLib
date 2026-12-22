/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Grothendieck.Cartesian
public import ReasLib.CategoryTheory.Sites.Simplicial.Operators
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.CategoryTheory.Limits.FiniteConnected.Preserves
public import ReasLib.CategoryTheory.Sites.Simplicial.DerivedMorphism
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.Sites.Topos.Composition

/-!
# Coface descent for sheaves on a fiberwise simplicial site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial
open CategoryTheory.SimplicialSites (vertexOp edgeOp)

noncomputable section

universe u v w

namespace CategoryTheory.Grothendieck.Sheaf

variable (C : SimplicialObject Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [IsFiberwiseSite C J]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [HasWeakSheafify (topology C J) (Type w)]
variable (A : Type (w + 1)) [Category.{w} A]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck A]
variable [HasWeakSheafify (topology C J) A]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj (op n))ᵒᵖ ⥤ A),
    (C.map φ.op).toFunctor.op.HasPointwiseRightKanExtension P]

/-- Equal simplex operators induce the same sheaf inverse image. -/
def recodeInverseImage {m n : SimplexCategory} {φ ψ : m ⟶ n} (h : φ = ψ) :
    sheafInverseImage C J A φ ≅ sheafInverseImage C J A ψ :=
  eqToIso (congrArg (fun t : m ⟶ n ↦ sheafInverseImage C J A t) h)

/-- Inverse image along an identity simplex operator identifies with the identity functor. -/
def inverseImageIdIso (n : SimplexCategory) :
    sheafInverseImage C J A (𝟙 n) ≅ 𝟭 (Sheaf (J (op n)).toGrothendieck A) :=
  let e :
      (Functor.whiskeringLeft (C.obj (op n))ᵒᵖ (C.obj (op n))ᵒᵖ A).obj
        (C.map (𝟙 n).op).toFunctor.op ≅ 𝟭 ((C.obj (op n))ᵒᵖ ⥤ A) :=
    (Functor.whiskeringLeft _ _ A).mapIso
        (NatIso.op (Cat.Hom.toNatIso (eqToIso (C.map_id (op n))))).symm ≪≫
      Functor.whiskeringLeftObjIdIso
  Functor.isoWhiskerLeft (sheafToPresheaf (J (op n)).toGrothendieck A)
      (Functor.isoWhiskerRight e (presheafToSheaf (J (op n)).toGrothendieck A) ≪≫
        Functor.leftUnitor _) ≪≫
    (sheafificationNatIso (J (op n)).toGrothendieck A).symm

namespace FaceDescent

variable {C J A}

end FaceDescent

namespace FaceDescent

variable {C J A}

end FaceDescent

attribute [instance] cartesian_isCartesian

end CategoryTheory.Grothendieck.Sheaf
