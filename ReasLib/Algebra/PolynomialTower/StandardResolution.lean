/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.PolynomialTower
public import ReasLib.Algebra.PolynomialSite.Resolution

/-!
# Functorial standard polynomial resolutions

For an injective map in a ring tower, the standard resolutions form polynomial
squares. Tensoring their second algebras with the intermediate ring gives an
augmented simplicial polynomial algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.SimplicialObject
open CategoryTheory.CommRingCat.Under.PolynomialResolution
open Algebra.PolynomialSite

noncomputable section

universe u

namespace Algebra.PolynomialTower

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The algebra structure on the second algebra induced by the horizontal map of a square. -/
@[reducible] def algebraPQ (X : PolynomialTower A B C) : Algebra (P X) (Q X) :=
  (toQ X).hom.toRingHom.toAlgebra

end Algebra.PolynomialTower

namespace Algebra.CotangentComplex

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]

/-- The map of algebras under the initial ring induced by the tower map. -/
def underHom : (CommRingCat.of A).mkUnder B ⟶ (CommRingCat.of A).mkUnder C :=
  Under.homMk (CommRingCat.ofHom (algebraMap B C)) (by
    ext a
    exact (IsScalarTower.algebraMap_apply A B C a).symm)

end Algebra.CotangentComplex
