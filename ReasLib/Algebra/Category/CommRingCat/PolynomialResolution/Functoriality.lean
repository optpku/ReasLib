/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.CategoryTheory.CommSq

/-!
# Functoriality of standard polynomial resolutions

A commutative square of rings induces a map between their standard polynomial resolutions,
with the target restricted along the coefficient map. Its components are recursively defined
maps of iterated free algebras.
-/

@[expose] public section

open CommRingCat.Under.FreeAlgebra
open CategoryTheory
open Opposite
open Under

universe u

noncomputable section

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

/-- The polynomial ring map induced by a coefficient homomorphism and a variable map. -/
def mvPolynomialRingHom {R S : Type u} [CommRing R] [CommRing S] {E F : Type u}
    (α : R →+* S) (φ : E → F) :
    MvPolynomial E R →+* MvPolynomial F S :=
  (AlgHom.toRingHom
      (MvPolynomial.rename φ : MvPolynomial E S →ₐ[S] MvPolynomial F S)).comp
    (MvPolynomial.map α)

end CategoryTheory.CommRingCat.Under.PolynomialResolution
