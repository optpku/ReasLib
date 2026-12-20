/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal

/-!
# Instances for Artinian local algebras

The carrier of an object of `ArtinianLocalAlgCat Λ k` comes with a
`Λ`-algebra structure and is a local Artinian ring. This module registers
these stored structures as typeclass instances. It also registers that each
morphism is a local ring homomorphism, so an element of the source is a unit
whenever its image is a unit.
-/

@[expose] public section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

attribute [instance] Hom.isLocalHom

/-- The carrier of an Artinian local algebra has its stored algebra structure. -/
instance instAlgebraCarrier (A : ArtinianLocalAlgCat Λ k) : Algebra Λ A.carrier :=
  A.algebra

/-- The carrier of an Artinian local algebra has its stored local-ring structure. -/
instance instIsLocalRingCarrier (A : ArtinianLocalAlgCat Λ k) : IsLocalRing A.carrier :=
  A.isLocalRing

/-- The carrier of an Artinian local algebra has its stored Artinian-ring structure. -/
instance instIsArtinianRingCarrier (A : ArtinianLocalAlgCat Λ k) : IsArtinianRing A.carrier :=
  A.isArtinianRing

end ArtinianLocalAlgCat
