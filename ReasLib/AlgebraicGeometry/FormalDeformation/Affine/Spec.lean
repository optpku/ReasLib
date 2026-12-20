/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Affine

/-!
# Spectrum of algebra deformations

Spectrum sends a flat algebra deformation to its associated flat scheme deformation
and preserves the Artinian base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace FlatSchemeCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The structure morphism `Spec Q ⟶ Spec A` of a flat algebra pair. -/
def specStructureHomOf (Y : FlatAlgebraCat Λ k) :
    Spec (CommRingCat.of Y.algebra) ⟶ Spec (CommRingCat.of Y.base.carrier) :=
  Spec.map (CommRingCat.ofHom (algebraMap Y.base.carrier Y.algebra))

variable (Λ k) (P : Type u) [CommRing P] [Algebra k P]

end FlatSchemeCat

