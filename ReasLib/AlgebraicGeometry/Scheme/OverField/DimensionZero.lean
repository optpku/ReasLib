/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import Mathlib.AlgebraicGeometry.Artinian
public import ReasLib.AlgebraicGeometry.Scheme.Stalk.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Coproduct

/-!
# Zero-dimensional schemes over a field

This file records the coproduct presentation of a zero-dimensional locally
algebraic scheme and the affine and finite consequences in the algebraic case.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- Explicit data presenting a scheme over a field as a coproduct of spectra of
finite-dimensional local Artinian algebras over that field. -/
structure FiniteLocalArtinianCoproduct (X : SchemeOverField k) where
  /-- The indexing type for the components. -/
  ι : Type u
  /-- The commutative algebra over the base field attached to each component. -/
  algebra : ι → CommAlgOverField k
  /-- Each component algebra is local. -/
  isLocalRing : ∀ i, IsLocalRing (algebra i)
  /-- Each component algebra is Artinian. -/
  isArtinianRing : ∀ i, IsArtinianRing (algebra i)
  /-- Each component algebra is finite-dimensional over the base field. -/
  finiteDimensional : ∀ i, FiniteDimensional k (algebra i)
  /-- The given scheme is isomorphic over the base field to the coproduct of the
  component spectra. -/
  iso : X ≅ sigmaSpec ι algebra

/-- The canonical morphism from the coproduct of the component spectra to the base
spectrum. -/
def FiniteLocalArtinianCoproduct.toSpec {X : SchemeOverField k}
    (D : FiniteLocalArtinianCoproduct X) :
    (∐ fun i : D.ι ↦ Spec (CommRingCat.of (D.algebra i))) ⟶
      Spec (CommRingCat.of k) :=
  (sigmaSpec D.ι D.algebra).hom

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry.Algebraic

variable {k : Type u} [Field k]

end AlgebraicGeometry.Algebraic
