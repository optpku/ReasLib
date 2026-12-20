/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal

/-!
# Artinian local algebras as complete local algebras

The maximal ideal of a commutative Artinian local ring is nilpotent, so its
maximal-adic filtration eventually vanishes and the ring is complete for that
filtration. This module registers completeness for the carrier of an
`ArtinianLocalAlgCat Λ k` object.

The construction `ArtinianLocalAlgCat.toComplete` uses this completeness and
the Noetherian property of Artinian rings to view the same `Λ`-algebra as an
object of `CompleteLocalAlgCat Λ k`, with the same identification of its
residue field with `k`.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {Λ k}

/-- An Artinian local commutative ring is complete for its maximal-adic topology. -/
private abbrev completeLocalOfArtinian (ring : Type*) [CommRing ring] [IsLocalRing ring]
    [IsArtinianRing ring] : IsCompleteLocalRing ring := inferInstance

/-- An Artinian local ring is complete for the maximal-adic topology. -/
instance instIsCompleteLocalRing_carrier (A : ArtinianLocalAlgCat Λ k) :
    IsCompleteLocalRing A.carrier :=
  @completeLocalOfArtinian A.carrier A.carrier.commRing A.isLocalRing A.isArtinianRing

/-- View an Artinian local `Λ`-algebra as a complete local `Λ`-algebra. -/
noncomputable def toComplete (A : ArtinianLocalAlgCat Λ k) : CompleteLocalAlgCat Λ k :=
  @CompleteLocalAlgCat.of Λ k _ _ _ _ _ A.carrier A.carrier.commRing A.algebra
    (@instIsNoetherianRingOfIsArtinianRing A.carrier A.carrier.commRing.toRing A.isArtinianRing)
    (instIsCompleteLocalRing_carrier A)
    A.residueFieldIso

end ArtinianLocalAlgCat
