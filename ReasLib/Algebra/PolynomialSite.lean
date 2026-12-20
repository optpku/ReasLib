/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Polynomial algebras and the opposite site C_{B/A}

Polynomial algebras over a commutative ring form a full subcategory of the slice over
a fixed target algebra. Its opposite is the polynomial site `C_{B/A}`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Algebra

/-- An `A`-algebra is polynomial when it is isomorphic to a multivariate polynomial algebra
over `A`. -/
class IsPolynomial (A P : Type u) [CommRing A] [CommRing P] [Algebra A P] : Prop where
  /-- There is an `A`-algebra identification with `MvPolynomial σ A` for some type of
  variables. -/
  exists_repr : ∃ σ : Type u, Nonempty (P ≃ₐ[A] MvPolynomial σ A)

end Algebra

namespace MvPolynomial

/-- Multivariate polynomial algebras are polynomial algebras. -/
instance instIsPolynomial {A : Type u} [CommRing A] {σ : Type u} :
    Algebra.IsPolynomial A (MvPolynomial σ A) where
  exists_repr := ⟨σ, ⟨AlgEquiv.refl⟩⟩

end MvPolynomial

namespace Algebra

/-- The object property on `Over (CommAlgCat.of A B)` of having a polynomial `A`-algebra as
source. -/
abbrev isPolynomialOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    ObjectProperty (Over (CommAlgCat.of A B)) :=
  fun X ↦ IsPolynomial A X.left

/-- The category of `A`-algebra maps `P ⟶ B` with `P` a polynomial algebra over `A`. -/
abbrev PolynomialOver (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (isPolynomialOver A B).FullSubcategory

/-- The opposite of the category of polynomial `A`-algebra maps to `B`, with the chaotic
topology `⊥` in which all presheaves are sheaves. -/
abbrev PolynomialSite (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :=
  (PolynomialOver A B)ᵒᵖ

namespace PolynomialOver

/-- The polynomial object `A[σ] ⟶ B` associated to a generating map `σ → B`. -/
noncomputable def ofGenerators (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {σ : Type u} (f : σ → B) : PolynomialOver A B where
  obj := Over.mk (CommAlgCat.ofHom (MvPolynomial.aeval f))
  property := MvPolynomial.instIsPolynomial

end PolynomialOver

namespace PolynomialSite

end PolynomialSite

end Algebra

namespace CommAlgCat.Over.Polynomial

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- A polynomial algebra over a target algebra, specified by a variable type and an
augmentation from the multivariate polynomial algebra. -/
noncomputable def ofMvPolynomial (ι : Type u) (aug : MvPolynomial ι A →ₐ[A] B) :
    Algebra.PolynomialOver A B where
  obj := Over.mk (CommAlgCat.ofHom aug)
  property := MvPolynomial.instIsPolynomial

end CommAlgCat.Over.Polynomial
