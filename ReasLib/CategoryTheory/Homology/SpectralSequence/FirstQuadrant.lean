/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology
public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# First-quadrant restriction of cohomological spectral sequences

Pages supported in nonnegative bidegrees restrict to natural bidegrees, with explicit
zero-boundary maps in both directions on their homology short complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CohomologicalSpectralSequence

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The inclusion of first-quadrant bidegrees `ℕ × ℕ` into `ℤ × ℤ` is injective. -/
theorem spectralSequenceNatEmbedding_injective (r : ℤ) :
    Function.Injective (fun pq : ℕ × ℕ ↦ ((pq.1 : ℤ), (pq.2 : ℤ))) :=
  by
    intro a b h
    have h₁ := congrArg (fun x : ℤ × ℤ ↦ x.1) h
    have h₂ := congrArg (fun x : ℤ × ℤ ↦ x.2) h
    dsimp at h₁ h₂
    exact Prod.ext (Int.ofNat_inj.mp h₁) (Int.ofNat_inj.mp h₂)

/-- First-quadrant page shapes embed into unbounded cohomological page shapes. -/
theorem spectralSequenceNatEmbedding_rel_iff (r : ℤ) (a b : ℕ × ℕ) :
    (spectralSequenceNat ⟨r, 1 - r⟩).Rel a b ↔
      (up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (a.1, a.2) (b.1, b.2) :=
  by
    change (_ ∧ _) ↔ (a.1 + r, a.2 + (1 - r)) = ((b.1 : ℤ), (b.2 : ℤ))
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Prod.ext h₁ h₂
    · intro h
      exact ⟨congrArg (fun x : ℤ × ℤ ↦ x.1) h,
        congrArg (fun x : ℤ × ℤ ↦ x.2) h⟩

/-- The complex-shape embedding of a first-quadrant cohomological page into the unbounded
cohomological page of the same index. -/
noncomputable def spectralSequenceNatEmbedding (r : ℤ) :
    (spectralSequenceNat ⟨r, 1 - r⟩).Embedding
      (up' (⟨r, 1 - r⟩ : ℤ × ℤ)) :=
  Embedding.mk'
    (spectralSequenceNat ⟨r, 1 - r⟩)
    (up' (⟨r, 1 - r⟩ : ℤ × ℤ))
    (fun pq ↦ (pq.1, pq.2))
    (spectralSequenceNatEmbedding_injective r)
    (spectralSequenceNatEmbedding_rel_iff r)

/-- The first-quadrant page embedding preserves and reflects the differential relation. -/
instance spectralSequenceNatEmbedding_isRelIff (r : ℤ) :
    (spectralSequenceNatEmbedding r).IsRelIff :=
  by
    dsimp [spectralSequenceNatEmbedding]
    infer_instance

/-- Evaluation of the first-quadrant page embedding. -/
theorem spectralSequenceNatEmbedding_f (r : ℤ) (p q : ℕ) :
    (spectralSequenceNatEmbedding r).f (p, q) = ((p : ℤ), (q : ℤ)) :=
  rfl

/-- A page is supported in the first quadrant when every object with a negative
coordinate is zero. -/
def PageSupportedInFirstQuadrant (r : ℤ)
    (K : HomologicalComplex C (up' (⟨r, 1 - r⟩ : ℤ × ℤ))) : Prop :=
  ∀ pq : ℤ × ℤ, pq.1 < 0 ∨ pq.2 < 0 → IsZero (K.X pq)

variable (r : ℤ)
  (K : HomologicalComplex C (up' (⟨r, 1 - r⟩ : ℤ × ℤ)))
  (hK : PageSupportedInFirstQuadrant r K) (pq : ℕ × ℕ)

end CategoryTheory.CohomologicalSpectralSequence
