/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.IntegerProgramming.CornerPolyhedron
public import ReasLib.Optimization.IntegerProgramming.LatticeFree
public import Mathlib.RingTheory.Ideal.Operations
import ReasLib.Analysis.Convex.Segment
import ReasLib.Optimization.IntegerProgramming.IntegerHyperplane
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice-free split slabs

The closed slab between consecutive integer levels of a nonzero integer
linear form is convex, and its interior contains no integer point. It is
maximal lattice-free when both boundary hyperplanes contain an integer point.
Relatively prime coefficients ensure such points on both boundaries.

A split supported on the integer-coordinate prefix gives a slab whose interior
avoids the mixed-integer lattice. Any point with a fractional prefix coordinate
lies in the interior of a slab obtained by splitting on that coordinate.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

open scoped BigOperators Matrix

public section

noncomputable section

namespace SplitSlab

open ReasLib.Optimization.IntegerProgramming

variable {n p : ℕ}

/-- The split linear form `πx` on `ℝ^n` is the dot product of the integral normal with
the restriction of `x` to its first `p` coordinates. -/
@[expose] def prefixDot
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (x : Fin n → ℝ) : ℝ :=
  Int.realDotProduct π (fun i ↦ x (Fin.castLE hpn i))

/-- The strip `K = {x ∈ ℝ^p : π₀ ≤ πx ≤ π₀ + 1}` cut out by an integral split pair
`(π, π₀)`. -/
@[expose] def slab
    (π : Fin p → ℤ)
    (π0 : ℤ) : Set (Fin p → ℝ) :=
  {x | (π0 : ℝ) ≤ Int.realDotProduct π x ∧ Int.realDotProduct π x ≤ (π0 : ℝ) + 1}

/-- Membership in `slab π π0` is exactly the displayed double inequality
`π₀ ≤ πx ≤ π₀ + 1`. -/
theorem mem_slab_iff
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (x : Fin p → ℝ) :
    x ∈ slab π π0 ↔
      (π0 : ℝ) ≤ Int.realDotProduct π x ∧ Int.realDotProduct π x ≤ (π0 : ℝ) + 1 :=
  Iff.rfl

/-- The split set `C = K × ℝ^(n - p)` written directly in `ℝ^n` by using the split inequality on
the first `p` coordinates. -/
@[expose] def prefixSlab
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ) : Set (Fin n → ℝ) :=
  (fun x i ↦ x (Fin.castLE hpn i)) ⁻¹' slab π π0

/-- Membership in `prefixSlab hpn π π0` is exactly the displayed split inequality on the first
`p` coordinates. -/
theorem mem_prefixSlab_iff
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (x : Fin n → ℝ) :
    x ∈ prefixSlab hpn π π0 ↔
      (π0 : ℝ) ≤ prefixDot hpn π x ∧
        prefixDot hpn π x ≤ (π0 : ℝ) + 1 :=
  Iff.rfl

/-- The signed gap `ε = π x̄ - π₀` from the lower split level, measured by the
prefix split linear form. -/
@[expose] def lowerGap
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ) : ℝ :=
  prefixDot hpn π xbar - (π0 : ℝ)

/-- `lowerGap hpn π π0 xbar` unfolds to `π x̄ - π₀`. -/
theorem lowerGap_def
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ) :
    lowerGap hpn π π0 xbar =
      prefixDot hpn π xbar - (π0 : ℝ) :=
  rfl

/-- The split linear form distributes over a linear combination with two real weights. -/
theorem dot_smul_add
    (π : Fin p → ℤ)
    (a b : ℝ)
    (x y : Fin p → ℝ) :
    Int.realDotProduct π (a • x + b • y) =
      a * Int.realDotProduct π x + b * Int.realDotProduct π y := by
  simp only [Int.realDotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- The prefix split linear form distributes over translated ray
directions. -/
theorem prefixDot_add_smul
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (x r : Fin n → ℝ)
    (t : ℝ) :
    prefixDot hpn π (x + t • r) =
      prefixDot hpn π x + t * prefixDot hpn π r := by
  change Int.realDotProduct π ((fun i ↦ x (Fin.castLE hpn i)) + t • (fun i ↦ r (Fin.castLE hpn i))) = _
  simpa only [prefixDot, one_smul, one_mul] using
    dot_smul_add π 1 t (fun i ↦ x (Fin.castLE hpn i)) (fun i ↦ r (Fin.castLE hpn i))

/-- Perturbing a slab point along one coordinate changes the split linear
form by that coordinate's coefficient times the step size. -/
theorem dot_add_smul_single
    (π : Fin p → ℤ)
    (x : Fin p → ℝ)
    (i : Fin p)
    (t : ℝ) :
    Int.realDotProduct π (x + t • Pi.single i (1 : ℝ)) =
      Int.realDotProduct π x + t * (π i : ℝ) := by
  -- Only the `i`th summand survives the `Pi.single` perturbation.
  have hsingle : Int.realDotProduct π (Pi.single i (1 : ℝ)) = (π i : ℝ) := by
    rw [Int.realDotProduct_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  calc
    Int.realDotProduct π (x + t • Pi.single i (1 : ℝ)) =
        Int.realDotProduct π x + t * Int.realDotProduct π (Pi.single i (1 : ℝ)) := by
          simpa using dot_smul_add π 1 t x (Pi.single i (1 : ℝ))
    _ = Int.realDotProduct π x + t * (π i : ℝ) := by rw [hsingle]

/-- Perturbing a split-set point along one prefix coordinate changes the
prefix split linear form by that coordinate's coefficient times the step size. -/
theorem prefixDot_add_smul_single
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (x : Fin n → ℝ)
    (i : Fin p)
    (t : ℝ) :
    prefixDot hpn π (x + t • Pi.single (Fin.castLE hpn i) (1 : ℝ)) =
      prefixDot hpn π x + t * (π i : ℝ) := by
  have hrestrict :
      (fun j ↦ (Pi.single (Fin.castLE hpn i) (1 : ℝ) : Fin n → ℝ) (Fin.castLE hpn j)) =
        Pi.single i (1 : ℝ) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp
    · have hcast : Fin.castLE hpn j ≠ Fin.castLE hpn i :=
        fun heq ↦ hji (Fin.castLE_injective hpn heq)
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hcast]
  change Int.realDotProduct π ((fun j ↦ x (Fin.castLE hpn j)) +
      t • (fun j ↦ (Pi.single (Fin.castLE hpn i) (1 : ℝ) : Fin n → ℝ) (Fin.castLE hpn j))) = _
  rw [hrestrict]
  exact dot_add_smul_single π (fun j ↦ x (Fin.castLE hpn j)) i t

/-- A boundary point of a split slab with nonzero normal cannot lie in
its interior. -/
lemma not_mem_interior_slab_of_boundary
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ)
    (x : Fin p → ℝ)
    (hx :
      Int.realDotProduct π x = (π0 : ℝ) ∨
        Int.realDotProduct π x = (π0 : ℝ) + 1) :
    x ∉ interior (slab π π0) := by
  intro hxint
  classical
  have hnonzero_coord : ∃ i : Fin p, π i ≠ 0 := by
    by_contra h
    apply hπ
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hnonzero_coord
  have hiR : (π i : ℝ) ≠ 0 := by
    exact_mod_cast hi
  have hpreimage :
      {t : ℝ | x + t • Pi.single i (1 : ℝ) ∈ interior (slab π π0)} ∈ nhds (0 : ℝ) := by
    have hcont : Continuous fun t : ℝ ↦ x + t • Pi.single i (1 : ℝ) := by
      continuity
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hxint)
  rcases Metric.mem_nhds_iff.mp hpreimage with ⟨ε, hεpos, hεsubset⟩
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact half_pos hεpos
  rcases hx with hx | hx
  · rcases lt_or_gt_of_ne hiR with hneg | hpos
    · have hy_mem : x + δ • Pi.single i (1 : ℝ) ∈ slab π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
          dsimp [δ]
          exact half_lt_self hεpos
      rw [mem_slab_iff] at hy_mem
      have hlt :
          Int.realDotProduct π (x + δ • Pi.single i (1 : ℝ)) < (π0 : ℝ) := by
        calc
          Int.realDotProduct π (x + δ • Pi.single i (1 : ℝ)) =
              Int.realDotProduct π x + δ * (π i : ℝ) := by
                rw [dot_add_smul_single]
          _ = (π0 : ℝ) + δ * (π i : ℝ) := by rw [hx]
          _ < (π0 : ℝ) := by nlinarith
      exact (not_le_of_gt hlt) hy_mem.1
    · have hy_mem : x + (-δ) • Pi.single i (1 : ℝ) ∈ slab π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr hδpos)]
          simpa [δ] using half_lt_self hεpos
      rw [mem_slab_iff] at hy_mem
      have hlt :
          Int.realDotProduct π (x + (-δ) • Pi.single i (1 : ℝ)) < (π0 : ℝ) := by
        calc
          Int.realDotProduct π (x + (-δ) • Pi.single i (1 : ℝ)) =
              Int.realDotProduct π x + (-δ) * (π i : ℝ) := by
                rw [dot_add_smul_single]
          _ = (π0 : ℝ) + (-δ) * (π i : ℝ) := by rw [hx]
          _ < (π0 : ℝ) := by nlinarith
      exact (not_le_of_gt hlt) hy_mem.1
  · rcases lt_or_gt_of_ne hiR with hneg | hpos
    · have hy_mem : x + (-δ) • Pi.single i (1 : ℝ) ∈ slab π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr hδpos)]
          simpa [δ] using half_lt_self hεpos
      rw [mem_slab_iff] at hy_mem
      have hgt :
          (π0 : ℝ) + 1 <
            Int.realDotProduct π (x + (-δ) • Pi.single i (1 : ℝ)) := by
        calc
          Int.realDotProduct π (x + (-δ) • Pi.single i (1 : ℝ)) =
              Int.realDotProduct π x + (-δ) * (π i : ℝ) := by
                rw [dot_add_smul_single]
          _ = ((π0 : ℝ) + 1) + (-δ) * (π i : ℝ) := by rw [hx]
          _ > (π0 : ℝ) + 1 := by nlinarith
      exact (not_le_of_gt hgt) hy_mem.2
    · have hy_mem : x + δ • Pi.single i (1 : ℝ) ∈ slab π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
          dsimp [δ]
          exact half_lt_self hεpos
      rw [mem_slab_iff] at hy_mem
      have hgt :
          (π0 : ℝ) + 1 <
            Int.realDotProduct π (x + δ • Pi.single i (1 : ℝ)) := by
        calc
          Int.realDotProduct π (x + δ • Pi.single i (1 : ℝ)) =
              Int.realDotProduct π x + δ * (π i : ℝ) := by
                rw [dot_add_smul_single]
          _ = ((π0 : ℝ) + 1) + δ * (π i : ℝ) := by rw [hx]
          _ > (π0 : ℝ) + 1 := by nlinarith
      exact (not_le_of_gt hgt) hy_mem.2

/-- A boundary point of a split set with nonzero normal cannot lie in its
interior. -/
lemma not_mem_interior_prefixSlab_of_boundary
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ)
    (x : Fin n → ℝ)
    (hx :
      prefixDot hpn π x = (π0 : ℝ) ∨
        prefixDot hpn π x = (π0 : ℝ) + 1) :
    x ∉ interior (prefixSlab hpn π π0) := by
  intro hxint
  classical
  have hnonzero_coord : ∃ i : Fin p, π i ≠ 0 := by
    by_contra h
    apply hπ
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hnonzero_coord
  have hiR : (π i : ℝ) ≠ 0 := by
    exact_mod_cast hi
  have hpreimage :
      {t : ℝ | x + t • Pi.single (Fin.castLE hpn i) (1 : ℝ) ∈ interior (prefixSlab hpn π π0)} ∈
        nhds (0 : ℝ) := by
    have hcont :
        Continuous fun t : ℝ ↦ x + t • Pi.single (Fin.castLE hpn i) (1 : ℝ) := by
      continuity
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hxint)
  rcases Metric.mem_nhds_iff.mp hpreimage with ⟨ε, hεpos, hεsubset⟩
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact half_pos hεpos
  rcases hx with hx | hx
  · rcases lt_or_gt_of_ne hiR with hneg | hpos
    · have hy_mem : x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ) ∈ prefixSlab hpn π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
          dsimp [δ]
          exact half_lt_self hεpos
      rw [mem_prefixSlab_iff] at hy_mem
      have hlt :
          prefixDot hpn π (x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ)) <
            (π0 : ℝ) := by
        calc
          prefixDot hpn π (x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ)) =
              prefixDot hpn π x + δ * (π i : ℝ) := by
                rw [prefixDot_add_smul_single]
          _ = (π0 : ℝ) + δ * (π i : ℝ) := by rw [hx]
          _ < (π0 : ℝ) := by nlinarith
      exact (not_le_of_gt hlt) hy_mem.1
    · have hy_mem : x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ) ∈ prefixSlab hpn π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr hδpos)]
          simpa [δ] using half_lt_self hεpos
      rw [mem_prefixSlab_iff] at hy_mem
      have hlt :
          prefixDot hpn π (x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ)) <
            (π0 : ℝ) := by
        calc
          prefixDot hpn π (x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ)) =
              prefixDot hpn π x + (-δ) * (π i : ℝ) := by
                rw [prefixDot_add_smul_single]
          _ = (π0 : ℝ) + (-δ) * (π i : ℝ) := by rw [hx]
          _ < (π0 : ℝ) := by nlinarith
      exact (not_le_of_gt hlt) hy_mem.1
  · rcases lt_or_gt_of_ne hiR with hneg | hpos
    · have hy_mem : x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ) ∈ prefixSlab hpn π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (neg_neg_iff_pos.mpr hδpos)]
          simpa [δ] using half_lt_self hεpos
      rw [mem_prefixSlab_iff] at hy_mem
      have hgt :
          (π0 : ℝ) + 1 <
            prefixDot hpn π
              (x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ)) := by
        calc
          prefixDot hpn π (x + (-δ) • Pi.single (Fin.castLE hpn i) (1 : ℝ)) =
              prefixDot hpn π x + (-δ) * (π i : ℝ) := by
                rw [prefixDot_add_smul_single]
          _ = ((π0 : ℝ) + 1) + (-δ) * (π i : ℝ) := by rw [hx]
          _ > (π0 : ℝ) + 1 := by nlinarith
      exact (not_le_of_gt hgt) hy_mem.2
    · have hy_mem : x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ) ∈ prefixSlab hpn π π0 := by
        exact interior_subset <| hεsubset <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
          dsimp [δ]
          exact half_lt_self hεpos
      rw [mem_prefixSlab_iff] at hy_mem
      have hgt :
          (π0 : ℝ) + 1 <
            prefixDot hpn π (x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ)) := by
        calc
          prefixDot hpn π (x + δ • Pi.single (Fin.castLE hpn i) (1 : ℝ)) =
              prefixDot hpn π x + δ * (π i : ℝ) := by
                rw [prefixDot_add_smul_single]
          _ = ((π0 : ℝ) + 1) + δ * (π i : ℝ) := by rw [hx]
          _ > (π0 : ℝ) + 1 := by nlinarith
      exact (not_le_of_gt hgt) hy_mem.2

/-- The strip
`K = {x ∈ ℝ^p : π₀ ≤ πx ≤ π₀ + 1}` is convex. -/
theorem convex_slab
    (π : Fin p → ℤ)
    (π0 : ℤ) :
    Convex ℝ (slab π π0) := by
  intro x hx y hy a b ha hb hab
  rw [mem_slab_iff] at hx hy ⊢
  -- Rewrite the split functional on the convex combination and combine the endpoint bounds.
  rw [dot_smul_add]
  have hxLower := mul_le_mul_of_nonneg_left hx.1 ha
  have hyLower := mul_le_mul_of_nonneg_left hy.1 hb
  have hxUpper := mul_le_mul_of_nonneg_left hx.2 ha
  have hyUpper := mul_le_mul_of_nonneg_left hy.2 hb
  have hsumLower :
      a * (π0 : ℝ) + b * (π0 : ℝ) ≤
        a * Int.realDotProduct π x + b * Int.realDotProduct π y :=
    add_le_add hxLower hyLower
  have hsumUpper :
      a * Int.realDotProduct π x + b * Int.realDotProduct π y ≤
        a * ((π0 : ℝ) + 1) + b * ((π0 : ℝ) + 1) :=
    add_le_add hxUpper hyUpper
  constructor
  · calc
      (π0 : ℝ) = (a + b) * (π0 : ℝ) := by rw [hab, one_mul]
      _ = a * (π0 : ℝ) + b * (π0 : ℝ) := by ring
      _ ≤ a * Int.realDotProduct π x + b * Int.realDotProduct π y := hsumLower
  · calc
      a * Int.realDotProduct π x + b * Int.realDotProduct π y
          ≤ a * ((π0 : ℝ) + 1) + b * ((π0 : ℝ) + 1) := hsumUpper
      _ = (a + b) * ((π0 : ℝ) + 1) := by ring
      _ = (π0 : ℝ) + 1 := by rw [hab, one_mul]

/-- For a nonzero split normal `π`, the strip
`K = {x ∈ ℝ^p : π₀ ≤ πx ≤ π₀ + 1}` is `ℤ^p`-free. -/
theorem is_lattice_free_slab
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ) :
    is_lattice_free (slab π π0) := by
  rw [is_lattice_free_iff]
  intro z
  -- The split value at an integer point is itself an integer, so only the boundary values are
  -- possible inside the width-one slab.
  have hvalue :
      Int.realDotProduct π (Int.cast ∘ z) = ((∑ i : Fin p, π i * z i : ℤ) : ℝ) := by
    simp only [Int.realDotProduct_eq_sum, Function.comp_apply]
    exact_mod_cast (rfl : (∑ i : Fin p, π i * z i : ℤ) = ∑ i : Fin p, π i * z i)
  intro hzint
  have hzmem : (Int.cast ∘ z) ∈ slab π π0 := interior_subset hzint
  rw [mem_slab_iff] at hzmem
  let m : ℤ := ∑ i : Fin p, π i * z i
  have hm_lowerR : (π0 : ℝ) ≤ (m : ℝ) := by
    calc
      (π0 : ℝ) ≤ Int.realDotProduct π (Int.cast ∘ z) := hzmem.1
      _ = (m : ℝ) := by simpa [m] using hvalue
  have hm_upperR : (m : ℝ) ≤ (π0 : ℝ) + 1 := by
    calc
      (m : ℝ) = Int.realDotProduct π (Int.cast ∘ z) := by simpa [m] using hvalue.symm
      _ ≤ (π0 : ℝ) + 1 := hzmem.2
  have hm_lower : (π0 : ℤ) ≤ m := by
    exact_mod_cast hm_lowerR
  have hm_upper : m ≤ π0 + 1 := by
    exact_mod_cast hm_upperR
  have hm_cases : m = π0 ∨ m = π0 + 1 := by
    by_cases hm0 : m = π0
    · exact Or.inl hm0
    · right
      have hmgt : π0 < m := lt_of_le_of_ne hm_lower (Ne.symm hm0)
      have hmge : π0 + 1 ≤ m := Int.add_one_le_iff.mpr hmgt
      exact le_antisymm hm_upper hmge
  have hboundary :
      Int.realDotProduct π (Int.cast ∘ z) = (π0 : ℝ) ∨
        Int.realDotProduct π (Int.cast ∘ z) = (π0 : ℝ) + 1 := by
    rcases hm_cases with hm | hm
    · left
      simp [hvalue, m, hm]
    · right
      simp [hvalue, m, hm]
  exact not_mem_interior_slab_of_boundary π hπ π0 (Int.cast ∘ z) hboundary hzint

/-- A point strictly between the two split-slab hyperplanes lies in the
interior of the slab. -/
lemma mem_interior_slab_of_strict
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (x : Fin p → ℝ)
    (hinside :
      (π0 : ℝ) < Int.realDotProduct π x ∧
        Int.realDotProduct π x < (π0 : ℝ) + 1) :
    x ∈ interior (slab π π0) := by
  let U : Set (Fin p → ℝ) :=
    {y | (π0 : ℝ) < Int.realDotProduct π y ∧
        Int.realDotProduct π y < (π0 : ℝ) + 1}
  have hU_open : IsOpen U := by
    -- The strict strip is the preimage of an open interval under a continuous linear form.
    have hcont : Continuous fun y : Fin p → ℝ ↦ Int.realDotProduct π y := by
      simp only [Int.realDotProduct_eq_sum]
      continuity
    dsimp [U]
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hxU : x ∈ U := hinside
  have hU_subset : U ⊆ slab π π0 := by
    intro y hy
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  exact mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_subset

/-- If each boundary hyperplane of the strip contains an integral point, the strip is
maximal lattice-free. Relatively prime coefficients supply such points at both integral levels. -/
theorem is_maximal_lattice_free_slab_of_boundary
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (hlower : ∃ z : Fin p → ℤ, Int.realDotProduct π (Int.cast ∘ z) = (π0 : ℝ))
    (hupper :
      ∃ z : Fin p → ℤ, Int.realDotProduct π (Int.cast ∘ z) = (π0 : ℝ) + 1) :
    is_maximal_lattice_free (slab π π0) := by
  classical
  obtain ⟨zlower, hzlower⟩ := hlower
  obtain ⟨zupper, hzupper⟩ := hupper
  have hπ : π ≠ 0 := by
    -- The two distinct boundary values force the split normal to be nonzero.
    intro hzero
    simp [Int.realDotProduct_eq_sum, hzero] at hzlower hzupper
    linarith
  rw [is_maximal_lattice_free_iff]
  refine ⟨convex_slab π π0, is_lattice_free_slab π hπ π0, ?_⟩
  intro L hKL hLconvex hLfree
  apply Set.Subset.antisymm ?_ hKL
  intro x hxL
  rw [mem_slab_iff]
  by_contra hxslab
  have hxoutside :
      Int.realDotProduct π x < (π0 : ℝ) ∨ (π0 : ℝ) + 1 < Int.realDotProduct π x := by
    by_cases hlower : (π0 : ℝ) ≤ Int.realDotProduct π x
    · right
      have hupper_not : ¬ Int.realDotProduct π x ≤ (π0 : ℝ) + 1 := by
        intro hupper
        exact hxslab ⟨hlower, hupper⟩
      exact lt_of_not_ge hupper_not
    · left
      exact lt_of_not_ge hlower
  rcases hxoutside with hbelow | habove
  · -- Push off from the lower boundary lattice point into the slab interior.
    have hzlower_mem : (Int.cast ∘ zlower) ∈ slab π π0 := by
      rw [mem_slab_iff]
      constructor <;> linarith [hzlower]
    have hzlower_mem_L : (Int.cast ∘ zlower) ∈ L := hKL hzlower_mem
    let δ : ℝ := 1 / (2 * ((π0 : ℝ) - Int.realDotProduct π x))
    have hgap : 0 < (π0 : ℝ) - Int.realDotProduct π x := by
      linarith
    have hδpos : 0 < δ := by
      dsimp [δ]
      apply one_div_pos.mpr
      nlinarith
    let y : Fin p → ℝ := (Int.cast ∘ zlower) + δ • ((Int.cast ∘ zlower) - x)
    have hsub :
        Int.realDotProduct π ((Int.cast ∘ zlower) - x) =
          Int.realDotProduct π (Int.cast ∘ zlower) - Int.realDotProduct π x := by
      -- Rewrite the difference as an affine combination so linearity applies directly.
      simpa [sub_eq_add_neg, one_smul] using
        dot_smul_add π 1 (-1) (Int.cast ∘ zlower) x
    have hy_value : Int.realDotProduct π y = (π0 : ℝ) + 1 / 2 := by
      -- The chosen `δ` lands exactly halfway between the two split hyperplanes.
      calc
        Int.realDotProduct π y
            = Int.realDotProduct π (Int.cast ∘ zlower) +
                δ * Int.realDotProduct π ((Int.cast ∘ zlower) - x) := by
                  dsimp [y]
                  simpa [one_smul] using
                    dot_smul_add π 1 δ (Int.cast ∘ zlower) ((Int.cast ∘ zlower) - x)
        _ = (π0 : ℝ) + δ * ((π0 : ℝ) - Int.realDotProduct π x) := by
              rw [hsub, hzlower]
        _ = (π0 : ℝ) + 1 / 2 := by
              dsimp [δ]
              have hgap_ne : (π0 : ℝ) - Int.realDotProduct π x ≠ 0 := by linarith
              field_simp [hgap_ne]
    have hy_between :
        (π0 : ℝ) < Int.realDotProduct π y ∧ Int.realDotProduct π y < (π0 : ℝ) + 1 := by
      constructor <;> rw [hy_value] <;> norm_num
    have hy_int_slab : y ∈ interior (slab π π0) := by
      -- Interior points are exactly those lying strictly between the two supporting hyperplanes.
      exact mem_interior_slab_of_strict π π0 y hy_between
    have hy_int_L : y ∈ interior L := interior_mono hKL hy_int_slab
    have hone : 0 < 1 + δ := by linarith
    have hone_ne : 1 + δ ≠ 0 := by linarith
    have hzlower_combo :
        (Int.cast ∘ zlower) =
          (1 / (1 + δ)) • y + (δ / (1 + δ)) • x := by
      -- Express the boundary point as a convex combination of the interior push-off and `x`.
      dsimp [y]
      simpa using eq_convexCombo_pushOff x (Int.cast ∘ zlower) hδpos
    have hzlower_int_L : (Int.cast ∘ zlower) ∈ interior L := by
      rw [hzlower_combo]
      exact hLconvex.combo_interior_self_mem_interior hy_int_L hxL
        (one_div_pos.mpr hone) (div_nonneg hδpos.le hone.le) (by field_simp [hone_ne])
    have hzlower_lattice : (Int.cast ∘ zlower) ∈ integerVectors p := by
      exact (mem_integerVectors_iff).2 ⟨zlower, rfl⟩
    exact (is_lattice_free.not_mem_interior hLfree hzlower_lattice) hzlower_int_L
  · -- Push off from the upper boundary lattice point back into the slab interior.
    have hzupper_mem : (Int.cast ∘ zupper) ∈ slab π π0 := by
      rw [mem_slab_iff]
      constructor <;> linarith [hzupper]
    have hzupper_mem_L : (Int.cast ∘ zupper) ∈ L := hKL hzupper_mem
    let δ : ℝ := 1 / (2 * (Int.realDotProduct π x - ((π0 : ℝ) + 1)))
    have hgap : 0 < Int.realDotProduct π x - ((π0 : ℝ) + 1) := by
      linarith
    have hδpos : 0 < δ := by
      dsimp [δ]
      apply one_div_pos.mpr
      nlinarith
    let y : Fin p → ℝ := (Int.cast ∘ zupper) + δ • ((Int.cast ∘ zupper) - x)
    have hsub :
        Int.realDotProduct π ((Int.cast ∘ zupper) - x) =
          Int.realDotProduct π (Int.cast ∘ zupper) - Int.realDotProduct π x := by
      -- Rewrite the difference as an affine combination so linearity applies directly.
      simpa [sub_eq_add_neg, one_smul] using
        dot_smul_add π 1 (-1) (Int.cast ∘ zupper) x
    have hy_value : Int.realDotProduct π y = (π0 : ℝ) + 1 / 2 := by
      -- The chosen `δ` lands exactly halfway between the two split hyperplanes.
      calc
        Int.realDotProduct π y
            = Int.realDotProduct π (Int.cast ∘ zupper) +
                δ * Int.realDotProduct π ((Int.cast ∘ zupper) - x) := by
                  dsimp [y]
                  simpa [one_smul] using
                    dot_smul_add π 1 δ (Int.cast ∘ zupper) ((Int.cast ∘ zupper) - x)
        _ = ((π0 : ℝ) + 1) +
              δ * (((π0 : ℝ) + 1) - Int.realDotProduct π x) := by
                rw [hsub, hzupper]
        _ = (π0 : ℝ) + 1 / 2 := by
              dsimp [δ]
              have hgap_ne : Int.realDotProduct π x - ((π0 : ℝ) + 1) ≠ 0 := by linarith
              field_simp [hgap_ne]
              ring
    have hy_between :
        (π0 : ℝ) < Int.realDotProduct π y ∧ Int.realDotProduct π y < (π0 : ℝ) + 1 := by
      constructor <;> rw [hy_value] <;> norm_num
    have hy_int_slab : y ∈ interior (slab π π0) := by
      -- Interior points are exactly those lying strictly between the two supporting hyperplanes.
      exact mem_interior_slab_of_strict π π0 y hy_between
    have hy_int_L : y ∈ interior L := interior_mono hKL hy_int_slab
    have hone : 0 < 1 + δ := by linarith
    have hone_ne : 1 + δ ≠ 0 := by linarith
    have hzupper_combo :
        (Int.cast ∘ zupper) =
          (1 / (1 + δ)) • y + (δ / (1 + δ)) • x := by
      -- Express the boundary point as a convex combination of the interior push-off and `x`.
      dsimp [y]
      simpa using eq_convexCombo_pushOff x (Int.cast ∘ zupper) hδpos
    have hzupper_int_L : (Int.cast ∘ zupper) ∈ interior L := by
      rw [hzupper_combo]
      exact hLconvex.combo_interior_self_mem_interior hy_int_L hxL
        (one_div_pos.mpr hone) (div_nonneg hδpos.le hone.le) (by field_simp [hone_ne])
    have hzupper_lattice : (Int.cast ∘ zupper) ∈ integerVectors p := by
      exact (mem_integerVectors_iff).2 ⟨zupper, rfl⟩
    exact (is_lattice_free.not_mem_interior hLfree hzupper_lattice) hzupper_int_L

/-- If the coefficients of `π` generate the unit ideal in `ℤ`, both boundary hyperplanes
contain integral points and the split slab is maximal lattice-free. -/
theorem is_maximal_lattice_free_slab_of_coprime
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (hcoprime : (Ideal.span (Set.range π) : Ideal ℤ) = ⊤) :
    is_maximal_lattice_free (slab π π0) := by
  have hp : 0 < p := by
    cases p with
    | zero =>
        simp at hcoprime
    | succ p =>
        exact Nat.succ_pos p
  refine is_maximal_lattice_free_slab_of_boundary π π0 ?_ ?_
  · obtain ⟨z, hz⟩ := integer_points_on_coprime_hyperplane hp π hcoprime π0
    refine ⟨z, ?_⟩
    have hz' : Int.realDotProduct π (Int.cast ∘ z) = ((π0 : ℤ) : ℝ) := by
      simp only [Int.realDotProduct_eq_sum, Function.comp_apply]
      exact_mod_cast hz
    simpa using hz'
  · obtain ⟨z, hz⟩ := integer_points_on_coprime_hyperplane hp π hcoprime (π0 + 1)
    refine ⟨z, ?_⟩
    have hz' : Int.realDotProduct π (Int.cast ∘ z) = ((π0 + 1 : ℤ) : ℝ) := by
      simp only [Int.realDotProduct_eq_sum, Function.comp_apply]
      exact_mod_cast hz
    simpa using hz'

/-- The split set
`C = {x ∈ ℝ^n : π₀ ≤ ∑_{j=1}^p π_j x_j ≤ π₀ + 1}` is convex. -/
theorem convex_prefixSlab
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ) :
    Convex ℝ (prefixSlab hpn π π0) := by
  intro x hx y hy a b ha hb hab
  exact (convex_slab π π0) hx hy ha hb hab

/-- For a nonzero split normal `π`, the interior of the split set contains no
point of `ℤ^p × ℝ^(n - p)`. -/
theorem disjoint_interior_prefixSlab
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ) :
    Disjoint (interior (prefixSlab hpn π π0)) (CornerPolyhedron.mixedIntegerPrefixLattice hpn) := by
  rw [Set.disjoint_left]
  intro x hxint hxmix
  classical
  rw [CornerPolyhedron.memMixedIntegerPrefixLatticeIff] at hxmix
  let z : Fin p → ℤ := fun i ↦ Classical.choose (hxmix i)
  have hz : ∀ i : Fin p, x (Fin.castLE hpn i) = (z i : ℝ) := by
    intro i
    exact Classical.choose_spec (hxmix i)
  -- The prefix split value at a mixed-integer point is an integer, so only the two boundary
  -- values are possible in the width-one split strip.
  have hvalue :
      prefixDot hpn π x = ((∑ i : Fin p, π i * z i : ℤ) : ℝ) := by
    calc
      prefixDot hpn π x =
          ∑ i : Fin p, (π i : ℝ) * ((z i : ℤ) : ℝ) := by
            rw [prefixDot, Int.realDotProduct_eq_sum]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hz i]
      _ = ((∑ i : Fin p, π i * z i : ℤ) : ℝ) := by
            exact_mod_cast (rfl : (∑ i : Fin p, π i * z i : ℤ) = ∑ i : Fin p, π i * z i)
  have hxmem : x ∈ prefixSlab hpn π π0 := interior_subset hxint
  rw [mem_prefixSlab_iff] at hxmem
  let m : ℤ := ∑ i : Fin p, π i * z i
  have hm_lowerR : (π0 : ℝ) ≤ (m : ℝ) := by
    calc
      (π0 : ℝ) ≤ prefixDot hpn π x := hxmem.1
      _ = (m : ℝ) := by simpa [m] using hvalue
  have hm_upperR : (m : ℝ) ≤ (π0 : ℝ) + 1 := by
    calc
      (m : ℝ) = prefixDot hpn π x := by simpa [m] using hvalue.symm
      _ ≤ (π0 : ℝ) + 1 := hxmem.2
  have hm_lower : (π0 : ℤ) ≤ m := by
    exact_mod_cast hm_lowerR
  have hm_upper : m ≤ π0 + 1 := by
    exact_mod_cast hm_upperR
  have hm_cases : m = π0 ∨ m = π0 + 1 := by
    by_cases hm0 : m = π0
    · exact Or.inl hm0
    · right
      have hmgt : π0 < m := lt_of_le_of_ne hm_lower (Ne.symm hm0)
      have hmge : π0 + 1 ≤ m := Int.add_one_le_iff.mpr hmgt
      exact le_antisymm hm_upper hmge
  have hboundary :
      prefixDot hpn π x = (π0 : ℝ) ∨
        prefixDot hpn π x = (π0 : ℝ) + 1 := by
    rcases hm_cases with hm | hm
    · left
      simp [hvalue, m, hm]
    · right
      simp [hvalue, m, hm]
  exact not_mem_interior_prefixSlab_of_boundary hpn π hπ π0 x hboundary hxint

/-- A closed prefix slab with nonzero integral normal is convex, and its interior
is disjoint from the mixed-integer prefix lattice. -/
theorem convex_and_disjoint_interior_prefixSlab
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ) :
    Convex ℝ (prefixSlab hpn π π0) ∧
      Disjoint (interior (prefixSlab hpn π π0)) (CornerPolyhedron.mixedIntegerPrefixLattice hpn) := by
  -- Package the two geometric claims already proved for the split set.
  exact ⟨convex_prefixSlab hpn π π0,
    disjoint_interior_prefixSlab hpn π hπ π0⟩

/-- A split set with nonzero integral normal is free of the mixed-integer prefix lattice. -/
theorem is_free_of_prefixSlab
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (hπ : π ≠ 0)
    (π0 : ℤ) :
    is_free_of (CornerPolyhedron.mixedIntegerPrefixLattice hpn) (prefixSlab hpn π π0) := by
  simpa [is_free_of] using
    disjoint_interior_prefixSlab hpn π hπ π0

/-- If one of the first `p` coordinates of `x̄` is nonintegral, then there is a
split pair `(π, π₀)` for which `x̄` lies strictly between the two split hyperplanes. -/
theorem exists_strict_split_of_fractional_prefix
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (hfrac :
      ∃ i : Fin p, xbar (Fin.castLE hpn i) ∉ Set.range (Int.cast : ℤ → ℝ)) :
    ∃ π : Fin p → ℤ, ∃ π0 : ℤ,
      (π0 : ℝ) < prefixDot hpn π xbar ∧
        prefixDot hpn π xbar < (π0 : ℝ) + 1 := by
  rcases hfrac with ⟨i, hi⟩
  let ξ : ℝ := xbar (Fin.castLE hpn i)
  refine ⟨Pi.single i 1, Int.floor ξ, ?_⟩
  have hform : prefixDot hpn (Pi.single i 1) xbar = ξ := by
    -- Choosing `π = Pi.single i 1` isolates the fractional prefix coordinate.
    rw [prefixDot, Int.realDotProduct_eq_sum, Finset.sum_eq_single i]
    · simp [ξ]
    · intro j _ hj
      have hcast : Fin.castLE hpn j ≠ Fin.castLE hpn i := by
        intro hEq
        exact hj ((Fin.castLE_injective hpn) hEq)
      by_cases hji : j = i
      · exact (hj hji).elim
      · simp [hji]
    · intro hiuniv
      simp at hiuniv
  have hfloor_le : ((Int.floor ξ : ℤ) : ℝ) ≤ ξ := Int.floor_le ξ
  have hfloor_ne : ((Int.floor ξ : ℤ) : ℝ) ≠ ξ := by
    intro hξ
    exact hi ⟨Int.floor ξ, hξ⟩
  have hlt_lower : ((Int.floor ξ : ℤ) : ℝ) < ξ := lt_of_le_of_ne hfloor_le hfloor_ne
  have hlt_upper : ξ < ((Int.floor ξ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one ξ
  simpa [hform, ξ] using And.intro hlt_lower hlt_upper

/-- If `x̄` lies strictly between the two split hyperplanes, then it belongs to
the interior of the split set. -/
theorem mem_interior_prefixSlab_of_strict
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (hinside :
      (π0 : ℝ) < prefixDot hpn π xbar ∧
        prefixDot hpn π xbar < (π0 : ℝ) + 1) :
    xbar ∈ interior (prefixSlab hpn π π0) := by
  let U : Set (Fin n → ℝ) :=
    {x | (π0 : ℝ) < prefixDot hpn π x ∧
        prefixDot hpn π x < (π0 : ℝ) + 1}
  have hU_open : IsOpen U := by
    -- The strict strip is the preimage of an open interval under a continuous linear form.
    have hcont : Continuous fun x : Fin n → ℝ ↦ prefixDot hpn π x := by
      simp only [prefixDot, Int.realDotProduct_eq_sum]
      continuity
    dsimp [U]
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hxU : xbar ∈ U := hinside
  have hU_subset : U ⊆ prefixSlab hpn π π0 := by
    intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  exact mem_interior_iff_mem_nhds.2 <|
    Filter.mem_of_superset (hU_open.mem_nhds hxU) hU_subset

/-- With `ε = π x̄ - π₀`, the strict split inequalities imply `0 < ε < 1`. -/
theorem lowerGap_mem_Ioo
    (hpn : p ≤ n)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (xbar : Fin n → ℝ)
    (hinside :
      (π0 : ℝ) < prefixDot hpn π xbar ∧
        prefixDot hpn π xbar < (π0 : ℝ) + 1) :
    lowerGap hpn π π0 xbar ∈ Set.Ioo (0 : ℝ) 1 := by
  -- Unfold `ε = π x̄ - π₀` and rewrite the strict strip inequalities into `0 < ε < 1`.
  rw [lowerGap_def]
  constructor
  · linarith [hinside.1]
  · linarith [hinside.2]

end SplitSlab
