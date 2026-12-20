/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Inclusion
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal

/-!
# Nilpotency and truncations of Artinian local algebras
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- Existence of a truncation index at which a positive maximal-adic power vanishes. -/
noncomputable def exists_nilpotencyIndex (A : ArtinianLocalAlgCat Λ k) :
    ∃ n, CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (n + 1) = ⊥ :=
  Exists.elim
    ((@isArtinianRing_iff_isNilpotent_maximalIdeal A.carrier A.carrier.commRing
      (@instIsNoetherianRingOfIsArtinianRing A.carrier A.carrier.commRing.toRing A.isArtinianRing)
      A.isLocalRing).mp A.isArtinianRing)
    (fun k hk ↦
      ⟨k, le_bot_iff.mp ((Ideal.pow_le_pow_right (Nat.le_succ k)).trans (le_of_eq hk))⟩)

/-- Least `n` such that `maximalIdeal A ^ (n + 1) = ⊥`, matching truncation indexing. -/
noncomputable def nilpotencyIndex (A : ArtinianLocalAlgCat Λ k) : ℕ :=
  @Nat.find (fun n ↦ CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (n + 1) = ⊥)
    (fun _ ↦ Classical.propDecidable _) (exists_nilpotencyIndex A)

/-- The maximal-adic power at `nilpotencyIndex A` is the zero ideal. -/
def nilpotencyIndex_pow_eq_bot (A : ArtinianLocalAlgCat Λ k) :
    CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (nilpotencyIndex A + 1) = ⊥ :=
  @Nat.find_spec (fun n ↦ CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (n + 1) = ⊥)
    (fun _ ↦ Classical.propDecidable _) (exists_nilpotencyIndex A)

/-- The canonical quotient algebra map to a maximal-adic truncation is local. -/
theorem toTruncation_isLocalHom (A : ArtinianLocalAlgCat Λ k) (n : ℕ) :
    IsLocalHom (@Ideal.Quotient.mkₐ Λ (toComplete A).carrier _ _ (toComplete A).algebra
      (CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (n + 1)) inferInstance) := by
  letI := A.isLocalRing
  letI := (toComplete A).isLocalRing
  have h := IsLocalHom.of_surjective
    (Ideal.Quotient.mk (CompleteLocalAlgCat.maximalIdeal (toComplete A) ^ (n + 1)))
    Ideal.Quotient.mk_surjective
  exact ⟨h.map_nonunit⟩

end ArtinianLocalAlgCat

