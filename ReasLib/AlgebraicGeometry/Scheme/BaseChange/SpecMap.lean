/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The spectrum morphism of an algebra

The algebra structure determines the map, with its source and target reversed
by the spectrum functor. The same map occurs for geometric points, residue-field
extensions, affine base change and adic completion.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineBaseChange

/-- The affine scheme morphism `Spec B ⟶ Spec A` induced by a commutative-algebra map `A → B`.
-/
abbrev specMap
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- Compute the spectrum morphism using the underlying ring homomorphism. -/
theorem specMap_eq (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    specMap A B = Spec.map (CommRingCat.ofHom (algebraMap A B)) :=
  rfl

end AlgebraicGeometry.Scheme.AffineBaseChange
