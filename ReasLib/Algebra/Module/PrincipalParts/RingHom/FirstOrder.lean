/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.PrincipalParts.FirstOrder
public import ReasLib.Algebra.Module.PrincipalParts.RingHom

/-!
# The first principal-parts sequence for an explicit ring homomorphism

This file bundles the first-order principal-parts sequence in `ModuleCat`.  It is the reusable
algebraic owner for sectionwise presheaf and sheaf constructions: callers provide the ring map and
bundled module, without rebuilding source-ring actions or scalar towers.

@stack 09CN
-/

@[expose] public section

open CategoryTheory KaehlerDifferential

universe u

noncomputable section

namespace PrincipalParts.RingHom.FirstOrder

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The cotangent tensor module `Ω[S⁄R] ⊗[S] M` attached to an explicit ring map. -/
noncomputable abbrev cotangent (σ : R →+* S) (M : ModuleCat.{u} S) : ModuleCat.{u} S :=
  -- Local instance justification (instance diamond): relative differentials are specialized to
  -- this explicit `σ`, and another map `R →+* S` can induce a competing algebra structure.
  letI : Algebra R S := σ.toAlgebra
  ModuleCat.of S (TensorProduct S (Ω[S⁄R]) M)

/-- The induced morphism on cotangent tensor modules. -/
noncomputable def cotangentMap (σ : R →+* S) {M N : ModuleCat.{u} S} (f : M ⟶ N) :
    cotangent σ M ⟶ cotangent σ N :=
  -- Local instance justification (instance diamond): the cotangent factor is formed relative to
  -- the explicit `σ`; maps with the same endpoints can define different relative objects.
  letI : Algebra R S := σ.toAlgebra
  ModuleCat.ofHom
    (TensorProduct.map (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R]) f.hom)

end PrincipalParts.RingHom.FirstOrder

end
