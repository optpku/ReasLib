/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite

/-!
# Polynomial commutative algebras over a target

Polynomial augmentations use the unrestricted category `Algebra.PolynomialOver`.
The cardinality bound on generating sets does not restrict its objects.
-/

@[expose] public section

open CategoryTheory

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

#check (Algebra.isPolynomialOver A B : ObjectProperty (Over (CommAlgCat.of A B)))
#check (Algebra.PolynomialOver A B : Type (u + 1))

#check (CommAlgCat.Over.Polynomial.ofMvPolynomial A B :
  (ι : Type u) → (MvPolynomial ι A →ₐ[A] B) → Algebra.PolynomialOver A B)

