/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Chaotic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Base change of the polynomial site `C_{B/A}`

Polynomial presentations form a full subcategory of the category of algebras over `B`.
A commutative square of rings induces the covariant functor sending a polynomial `A`-algebra map `P ⟶ B` to
`P ⊗[A] A' ⟶ B'`.
-/

@[expose] public section

open CategoryTheory Opposite
open Algebra.TensorProduct
open scoped TensorProduct Algebra.TensorProduct.Right

noncomputable section

universe u

/-- The point category `*` as `Discrete PUnit`. -/
abbrev RingedSite.pointSite : Type (u + 1) := Discrete PUnit.{u + 2}

namespace RingedSite.Cotangent

variable {A A' B B' : CommRingCat.{u}}

/-- The algebra structure on the codomain of a homomorphism of commutative rings. -/
@[reducible]
def algebraOfHom (f : A ⟶ B) : Algebra A B :=
  RingHom.toAlgebra f.hom

/-- The `A`-algebra structure on `B'` induced by the composite `α ≫ φ`. -/
@[reducible]
def algebraOfComp (α : A ⟶ B) (φ : B ⟶ B') : Algebra A B' :=
  RingHom.toAlgebra (φ.hom.comp α.hom)

/-- The full subcategory of algebra maps to `B` whose sources are polynomial over `A`. -/
abbrev PolynomialOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  ObjectProperty.FullSubcategory (fun P : Over (CommAlgCat.of A B) ↦
    ∃ σ : Type u, Nonempty (P.left ≃ₐ[A] MvPolynomial σ A))

/-- The category of polynomial `A`-algebra maps to `B` for the algebra structure of `α`. -/
abbrev polynomialOver (α : A ⟶ B) :=
  @PolynomialOver A B _ _ (algebraOfHom α)

/-- The polynomial presentation category uses the algebra structure induced by `α`. -/
theorem polynomialOver_eq (α : A ⟶ B) :
    polynomialOver α = @PolynomialOver A B _ _ (algebraOfHom α) :=
  rfl

/-- The opposite polynomial presentation category attached to a ring map `α`. -/
abbrev polynomialSite (α : A ⟶ B) :=
  (polynomialOver α)ᵒᵖ

/-- The polynomial site is the opposite of the polynomial presentation category. -/
theorem polynomialSite_eq (α : A ⟶ B) :
    polynomialSite α = (polynomialOver α)ᵒᵖ :=
  rfl

/-- Universe lift of commutative rings, used as coefficients on the large site `C_{B/A}`. -/
def uliftCommRing : CommRingCat.{u} ⥤ CommRingCat.{u + 1} where
  obj R := CommRingCat.of (ULift.{u + 1} R)
  map f :=
    CommRingCat.ofHom
      (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))

/-- The constant sheaf of a commutative ring on `C_{B/A}`. -/
def constSheaf (α : A ⟶ B) (R : CommRingCat.{u}) :
    Sheaf (⊥ : GrothendieckTopology (polynomialSite α)) CommRingCat.{u} :=
  ⟨(Functor.const _).obj R, Presheaf.isSheaf_bot _⟩

/-- Evaluation of the constant sheaf is constantly the given ring. -/
theorem constSheaf_obj (α : A ⟶ B) (R : CommRingCat.{u}) (X : (polynomialSite α)ᵒᵖ) :
    (constSheaf α R).obj.obj X = R :=
  rfl

/-- The morphism of constant sheaves induced by a ring map. -/
def constSheafMap (α : A ⟶ B) {R S : CommRingCat.{u}} (ψ : R ⟶ S) :
    constSheaf α R ⟶ constSheaf α S :=
  ObjectProperty.homMk ((Functor.const _).map ψ)

/-- The constant sheaf of rings `R` on the point, with lifted coefficients. -/
def pointRingSheaf (R : CommRingCat.{u}) :
    Sheaf (⊥ : GrothendieckTopology pointSite) CommRingCat.{u + 1} :=
  ⟨(Functor.const _).obj (CommRingCat.of (ULift.{u + 1} R)), Presheaf.isSheaf_bot _⟩

/-- The morphism of constant sheaves on the point induced by a ring map. -/
def pointRingSheafMap {R S : CommRingCat.{u}} (ψ : R ⟶ S) :
    pointRingSheaf R ⟶ pointRingSheaf S :=
  ObjectProperty.homMk ((Functor.const _).map (uliftCommRing.map ψ))

/-- The unique functor from `C_{B/A}` to the point. -/
abbrev starFunctor (α : A ⟶ B) : polynomialSite α ⥤ pointSite :=
  Functor.star.{u + 1, u, u + 1} (polynomialSite α)

namespace Functoriality

-- Local declaration justification (metaprogramming implementation): expose the private tensor-map body to its public morphism construction under Lean's module system.

-- Local declaration justification (metaprogramming implementation): the public morphism construction uses the private tensor-map implementation without publishing a second map API.

variable {α : A ⟶ B} {ρ : A ⟶ A'} {β : A' ⟶ B'} {φ : B ⟶ B'}

-- Local declaration justification (metaprogramming implementation): make the private identity law accessible to the public functor's proof field under Lean's module system.

-- Local declaration justification (metaprogramming implementation): make the private composition law accessible to the public functor's proof field under Lean's module system.

-- Local declaration justification (metaprogramming implementation): the public functor uses its two private law declarations without exporting proof-only API.

end Functoriality

end RingedSite.Cotangent
