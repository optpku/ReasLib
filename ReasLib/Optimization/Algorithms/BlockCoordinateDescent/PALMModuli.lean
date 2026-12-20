/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform bounds for PALM slice moduli

The two partial-gradient moduli are sampled along opposite
coordinates of a sequence of Euclidean pairs. For a bounded
sequence, the closure of each coordinate range is compact. Relative
local upper bounds on these closures therefore give uniform upper
bounds on the sampled moduli.
-/

public section

open scoped Topology

namespace PALM

universe u

/-- A nonnegative real function that is locally bounded above relative to a compact
set has a uniform upper bound on that set. -/
private theorem bddAbove_image_of_locally_bounded {E : Type u} [TopologicalSpace E]
    (K : Set E) (L : E → NNReal) (hCompact : IsCompact K)
    (hLocal : ∀ a ∈ K, ∃ C : NNReal, ∀ᶠ b in 𝓝[K] a, L b ≤ C) :
    BddAbove (L '' K) := by
  -- Cover the compact set with finitely many relative neighborhoods carrying local bounds.
  choose bound hBound using fun a : K ↦ hLocal a a.property
  obtain ⟨centers, hCover⟩ := hCompact.elim_nhdsWithin_subcover'
    (fun a ha ↦ {b | L b ≤ bound ⟨a, ha⟩}) (fun a ha ↦ hBound ⟨a, ha⟩)
  -- The maximum of those finitely many bounds controls every point of the set.
  refine ⟨centers.sup bound, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hCovered := hCover ha
  simp only [Set.mem_iUnion] at hCovered
  obtain ⟨center, hCenter, hLe⟩ := hCovered
  exact le_trans hLe (Finset.le_sup hCenter)

variable {n m : ℕ}
  (L₁ : EuclideanSpace ℝ (Fin m) → NNReal) (L₂ : EuclideanSpace ℝ (Fin n) → NNReal)
  (z : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))

/-- For a bounded sequence of pairs, relative local upper bounds for `L₁` on the
closure of the second-coordinate range give a uniform upper bound on the values
sampled at that coordinate. -/
theorem bddAbove_left_modulus (hBounded : Bornology.IsBounded (Set.range z))
    (hLocal : let K := closure (Set.range (fun k ↦ (z k).2))
      ∀ a ∈ K, ∃ C : NNReal, ∀ᶠ b in 𝓝[K] a, L₁ b ≤ C) :
    BddAbove (Set.range (fun k ↦ L₁ (z k).2)) := by
  -- Restrict the uniform bound on the compact closure to the second-coordinate samples.
  have hCompact : IsCompact (closure (Set.range (fun k ↦ (z k).2))) := by
    rw [Set.range_comp' Prod.snd]
    exact hBounded.image_snd.isCompact_closure
  rw [Set.range_comp' L₁]
  exact (bddAbove_image_of_locally_bounded _ L₁ hCompact hLocal).mono
    (Set.image_mono subset_closure)

/-- For a bounded sequence of pairs, relative local upper bounds for `L₂` on the
closure of the first-coordinate range give a uniform upper bound on the values
sampled at that coordinate. -/
theorem bddAbove_right_modulus (hBounded : Bornology.IsBounded (Set.range z))
    (hLocal : let K := closure (Set.range (fun k ↦ (z k).1))
      ∀ a ∈ K, ∃ C : NNReal, ∀ᶠ b in 𝓝[K] a, L₂ b ≤ C) :
    BddAbove (Set.range (fun k ↦ L₂ (z k).1)) := by
  -- Restrict the uniform bound on the compact closure to the first-coordinate samples.
  have hCompact : IsCompact (closure (Set.range (fun k ↦ (z k).1))) := by
    rw [Set.range_comp' Prod.fst]
    exact hBounded.image_fst.isCompact_closure
  rw [Set.range_comp' L₂]
  exact (bddAbove_image_of_locally_bounded _ L₂ hCompact hLocal).mono
    (Set.image_mono subset_closure)

end PALM
