/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.IntegerProgramming.KnapsackCover
public import ReasLib.Optimization.IntegerProgramming.KnapsackChvatal
import ReasLib.Analysis.Normed.CoordinateDual
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import ReasLib.LinearAlgebra.Pi
import ReasLib.Optimization.IntegerProgramming.KnapsackCoverFacets
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Extended knapsack cover inequalities

For a binary knapsack cover, the extension adjoins items whose weight is at least
the largest weight in the cover. The extended inequality bounds the sum of the
selected coordinates in this extension by the original cover cardinality minus one.

For positive weights in descending order and bounded by the capacity, a Chvátal
rounding presentation proves validity. When the cover is minimal, tight binary
points span the kernel of the supporting functional through their differences,
so the equality face is a facet of the knapsack polytope.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace ExtendedKnapsackCover

variable {n : ℕ}

/-- The extension `E(C)` of a cover `C` adjoins every index outside C whose weight is
at least every weight in `C`. The construction applies to any finite support. -/
def extend
    (a : Fin n → ℕ)
    (C : Finset (Fin n)) : Finset (Fin n) :=
  C ∪ Finset.univ.filter fun k ↦ k ∉ C ∧ ∀ j ∈ C, a j ≤ a k

/-- Membership in `extend a C` means either lying in `C` or lying outside `C` with weight
at least every cover weight. -/
theorem mem_extend_iff
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    (k : Fin n) :
    k ∈ extend a C ↔
      k ∈ C ∨ (k ∉ C ∧ ∀ j ∈ C, a j ≤ a k) := by
  simp [extend]

/-- Dotting the canonical cover indicator of `E(C)` with `x` recovers the left-hand side
`∑_{j ∈ E(C)} x_j` of the extended cover inequality. -/
private theorem indicator_dotProduct
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    (x : Fin n → ℝ) :
    cover_indicator (extend a C) ⬝ᵥ x =
      (extend a C).sum fun j ↦ x j := by
  exact coverIndicator_dot_eq_sum (extend a C) x

/-- The equality face cut out from the knapsack polytope by the extended cover inequality
attached to `C`, viewed as the equality slice `face_set`. -/
abbrev face
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n)) : Set (Fin n → ℝ) :=
  face_set
    (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
    (cover_indicator (extend a C))
    (cover_inequality_rhs C)

/-- Membership in `face a b C` means belonging to the knapsack polytope and
saturating the extended cover inequality. -/
theorem mem_face_iff
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ face a b C ↔
      x ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) ∧
        cover_indicator (extend a C) ⬝ᵥ x = cover_inequality_rhs C := by
  simpa [face] using
    (mem_face_set_iff :
      x ∈ face_set
            (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
            (cover_indicator (extend a C))
            (cover_inequality_rhs C) ↔
        x ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) ∧
          cover_indicator (extend a C) ⬝ᵥ x = cover_inequality_rhs C)

/-- Antitonicity lets us choose the smallest cover index as a pivot of
maximal cover weight. -/
private theorem exists_maxWeightPivot
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    (ha_desc : Antitone a)
    (hC_nonempty : C.Nonempty) :
    ∃ h ∈ C, ∀ j ∈ C, a j ≤ a h := by
  refine ⟨C.min' hC_nonempty, Finset.min'_mem C hC_nonempty, ?_⟩
  intro j hj
  -- The minimum index in the cover carries the maximal weight because `a` is antitone.
  exact ha_desc (Finset.min'_le C j hj)

/-- For positive weights and a pivot of maximal cover weight, the rounded pivot
coefficient vector dominates the indicator of the extended cover coordinatewise. -/
theorem indicator_le_coverCoeffs
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    (ha_pos : ∀ j, 0 < a j)
    {h : Fin n}
    (hhC : h ∈ C)
    (hhmax : ∀ j ∈ C, a j ≤ a h) :
    ∀ j, cover_indicator (extend a C) j ≤ KnapsackChvatal.coverCoeffs a C h j := by
  classical
  intro j
  by_cases hjC : j ∈ C
  · -- On the cover both coefficient vectors equal `1`.
    simp [cover_indicator, KnapsackChvatal.coverCoeffs_apply, mem_extend_iff, hjC]
  · by_cases hjE : j ∈ extend a C
    · rcases (mem_extend_iff a C j).mp hjE with (hjC' | ⟨_, hdom⟩)
      · exact (hjC hjC').elim
      have hh_le : a h ≤ a j := hdom h hhC
      have hpivot_pos : 0 < (a h : ℝ) := by
        exact_mod_cast ha_pos h
      have hratio_ge_one : 1 ≤ (a j : ℝ) / (a h : ℝ) := by
        rw [one_le_div hpivot_pos]
        simpa using (show (a h : ℝ) ≤ (a j : ℝ) by exact_mod_cast hh_le)
      have hfloor_pos : 0 < Int.floor ((a j : ℝ) / (a h : ℝ)) :=
        (Int.floor_pos).2 hratio_ge_one
      have hone_le :
          (1 : ℝ) ≤ (Int.floor ((a j : ℝ) / (a h : ℝ)) : ℝ) := by
        exact_mod_cast hfloor_pos
      -- Every index in `E(C) \ C` gets at least coefficient `1` in the rounded pivot vector.
      simpa [cover_indicator, KnapsackChvatal.coverCoeffs_apply, hjC, hjE] using hone_le
    · have hnot_all : ¬ ∀ i ∈ C, a i ≤ a j := by
        intro hall
        exact hjE ((mem_extend_iff a C j).mpr (Or.inr ⟨hjC, hall⟩))
      push Not at hnot_all
      rcases hnot_all with ⟨i, hiC, hij_lt⟩
      have hj_lt_h : a j < a h := lt_of_lt_of_le hij_lt (hhmax i hiC)
      have hpivot_pos : 0 < (a h : ℝ) := by
        exact_mod_cast ha_pos h
      have hratio_nonneg : 0 ≤ (a j : ℝ) / (a h : ℝ) := by
        exact div_nonneg (by exact_mod_cast Nat.zero_le (a j)) hpivot_pos.le
      have hratio_lt_one : (a j : ℝ) / (a h : ℝ) < 1 := by
        rw [div_lt_iff₀ hpivot_pos]
        simpa using (show (a j : ℝ) < (a h : ℝ) by exact_mod_cast hj_lt_h)
      have hfloor_zero : Int.floor ((a j : ℝ) / (a h : ℝ)) = 0 :=
        (Int.floor_eq_zero_iff).2 ⟨hratio_nonneg, hratio_lt_one⟩
      -- Outside `E(C)`, the rounded pivot vector gives coefficient `0`.
      simp [cover_indicator, KnapsackChvatal.coverCoeffs_apply, hjC, hjE, hfloor_zero]

/-- Every omit-one cover point remains tight for the extended cover
inequality because the extension contains `C` and the omit-one point vanishes off `C`. -/
private theorem omitPoint_mem_face
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j : Fin n}
    (hj : j ∈ C) :
    omitPoint C j ∈ face a b C := by
  have hrestricted :
      omitPoint C j ∈ cover_restricted_polytope a b C :=
    omitPoint_mem_coverRestrictedPolytope a b C hC hj
  rcases (mem_cover_restricted_polytope_iff a b C (omitPoint C j)).mp hrestricted with
    ⟨hxP, hxZero⟩
  rw [mem_face_iff]
  refine ⟨hxP, ?_⟩
  -- Split the extension sum into the cover part and the zero off-cover tail.
  rw [indicator_dotProduct]
  have hCsubset : C ⊆ extend a C := by
    intro i hi
    exact (mem_extend_iff a C i).mpr (Or.inl hi)
  calc
    (extend a C).sum (omitPoint C j)
      = C.sum (omitPoint C j) + (extend a C \ C).sum (omitPoint C j) := by
          simpa [add_comm, add_left_comm, add_assoc] using
            (Finset.sum_sdiff hCsubset (f := omitPoint C j)).symm
    _ = C.sum (omitPoint C j) := by
          have hzero :
              (extend a C \ C).sum (omitPoint C j) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro i hi
            have hi_not_mem_C : i ∉ C := (Finset.mem_sdiff.mp hi).2
            exact hxZero i hi_not_mem_C
          rw [hzero, add_zero]
    _ = cover_inequality_rhs C := omitPoint_coverSum_eq_rhs C hj

/-- Since every singleton item is feasible, the ambient `0,1`
knapsack polytope is full-dimensional. -/
private theorem ambient_finrank
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_le_b : ∀ j, a j ≤ b) :
    Module.finrank ℝ
        (affineSpan ℝ (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))).direction = n := by
  have hnonneg : ∀ j, 0 ≤ (a j : ℝ) := by
    intro j
    exact_mod_cast Nat.zero_le (a j)
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast Nat.zero_le b
  have hdim :=
    zero_one_knapsack_polytope_finrank_direction_affineSpan
      (fun i ↦ (a i : ℝ)) (b : ℝ) hnonneg hb_nonneg
  have hover :
      zero_one_knapsack_overweight_indices (fun i ↦ (a i : ℝ)) (b : ℝ) = ∅ := by
    ext j
    simp [zero_one_knapsack_overweight_indices, ha_le_b j]
  simpa [hover] using hdim

/-- For positive, antitone weights bounded by capacity, the extended inequality of a
minimal cover has a Chvátal presentation from the capacity row and the two coordinate bounds. -/
theorem chvatalPresentation
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_pos : ∀ j, 0 < a j)
    (ha_le_b : ∀ j, a j ≤ b)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C) :
    IsKnapsackChvatalPresentation
      a
      b
      (cover_indicator (extend a C))
      (C.card - 1) := by
  let _ := ha_le_b
  have hC_cover : IsKnapsackCover a b C := hC.toIsKnapsackCover
  have hC_nonempty : C.Nonempty := by
    by_contra hC_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
    have hsum_gt : b < C.sum a := (isKnapsackCover_iff a b C).mp hC_cover
    simp [hC_empty] at hsum_gt
  rcases exists_maxWeightPivot a C ha_desc hC_nonempty with ⟨h, hhC, hhmax⟩
  have hbase :
      IsKnapsackChvatalPresentation a b (KnapsackChvatal.coverCoeffs a C h) (C.card - 1) :=
    KnapsackChvatal.coverPresentation a b C hC h hhC hhmax
  refine
    KnapsackChvatal.presentation_of_le
      a
      b
      (KnapsackChvatal.coverCoeffs a C h)
      (cover_indicator (extend a C))
      (C.card - 1)
      hbase
      ?_
  -- Increase the lower-bound multipliers to lower the pivot coefficients to the extension
  -- indicator.
  intro j
  exact indicator_le_coverCoeffs a C ha_pos hhC hhmax j

/-- For positive, antitone weights bounded by capacity, the extended inequality of
a minimal cover is valid on the ambient binary knapsack polytope. -/
theorem valid_inequality
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_pos : ∀ j, 0 < a j)
    (ha_le_b : ∀ j, a j ≤ b)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C) :
    is_valid_inequality
      (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
      (cover_indicator (extend a C))
      (cover_inequality_rhs C) := by
  rw [zero_one_knapsack_polytope_eq_convexHull, is_valid_inequality_convexHull_iff,
    is_valid_inequality_iff]
  intro x hx
  rw [mem_zero_one_knapsack_set_iff] at hx
  rcases hx with ⟨hbin, hweight⟩
  have hx_nonneg (j : Fin n) : 0 ≤ x j := by
    obtain hxj | hxj := hbin j <;> simp [hxj]
  have hx_le_one (j : Fin n) : x j ≤ 1 := by
    obtain hxj | hxj := hbin j <;> simp [hxj]
  have hstrict := KnapsackChvatal.dotProduct_lt_rhs_add_one
    (chvatalPresentation a b ha_pos ha_le_b ha_desc C hC) hx_nonneg hx_le_one hweight
  let m : ℕ := (extend a C).sum fun j ↦ if x j = 1 then 1 else 0
  have hm_eq : cover_indicator (extend a C) ⬝ᵥ x = (m : ℝ) := by
    rw [coverIndicator_dot_eq_sum]
    -- The binary-point support sum is an integer because every coordinate is `0` or `1`.
    calc
      (extend a C).sum x
          = Finset.sum (extend a C)
              (fun j ↦ (((if x j = 1 then 1 else 0 : ℕ)) : ℝ)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              obtain hxj | hxj := hbin j
              · simp [hxj]
              · simp [hxj]
      _ = (m : ℝ) := by
            simp [m]
  have hm_lt : m < (C.card - 1) + 1 := by
    exact (Nat.cast_lt (α := ℝ)).mp (by
      simpa only [Nat.cast_add, Nat.cast_one, ← hm_eq] using hstrict)
  have hm_le : m ≤ C.card - 1 := Nat.lt_succ_iff.mp hm_lt
  have hC_nonempty : C.Nonempty := by
    have hC_cover : IsKnapsackCover a b C := hC.toIsKnapsackCover
    by_contra hC_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hC_empty
    have hsum_gt : b < C.sum a := (isKnapsackCover_iff a b C).mp hC_cover
    simp [hC_empty] at hsum_gt
  have hcard_one_le : 1 ≤ C.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hC_nonempty)
  have hm_le_real : (m : ℝ) ≤ ((C.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast hm_le
  simpa [hm_eq, cover_inequality_rhs_eq, Nat.cast_sub hcard_one_le] using hm_le_real

/-- A nonzero linear functional on `ℝ^n` has a codimension-one kernel.
-/
private lemma finrank_ker_eq_sub_one {L : (Fin n → ℝ) →ₗ[ℝ] ℝ}
    (hL : L ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L) = n - 1 := by
  let f : Module.Dual ℝ (Fin n → ℝ) := L
  have hf : f ≠ 0 := by
    simpa [f] using hL
  have hker_add_one :
      Module.finrank ℝ (LinearMap.ker L) + 1 = n := by
    simpa [f, Module.finrank_fintype_fun_eq_card] using f.finrank_ker_add_one_of_ne_zero hf
  exact Nat.eq_sub_of_add_eq hker_add_one

/-- If every point of a face lies on the same exposed level set, then
the face direction is contained in the kernel of the exposing functional. -/
private lemma direction_le_dotProduct_ker
    {F : Set (Fin n → ℝ)} {c x₀ : Fin n → ℝ} {δ : ℝ}
    (hx₀ : x₀ ∈ F)
    (hlevel : ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → c ⬝ᵥ x = δ) :
    (affineSpan ℝ F).direction ≤ LinearMap.ker (dotProductStrongDual c).toLinearMap := by
  let _ := hx₀
  refine (dotProductStrongDual c).toLinearMap.affineSpan_direction_le_ker_of_eq_on (b := δ) ?_
  intro x hx
  simpa only [ContinuousLinearMap.coe_coe, dotProductStrongDual_apply] using hlevel hx

/-- Subtracting two omit-one cover points isolates the corresponding
basis difference on the cover. -/
private theorem omitPoint_sub_omitPoint
    (C : Finset (Fin n))
    {i j : Fin n}
    (hi : i ∈ C)
    (hj : j ∈ C)
    (hij : i ≠ j) :
    omitPoint C i - omitPoint C j = Pi.single j (1 : ℝ) - Pi.single i 1 := by
  ext m
  by_cases hmj : m = j
  · subst hmj
    have hm_ne_i : m ≠ i := fun h ↦ hij h.symm
    simp [omitPoint, hj, hm_ne_i]
  · by_cases hmi : m = i
    · subst hmi
      simp [omitPoint, hi, hij]
    · by_cases hmC : m ∈ C
      · simp [omitPoint, hmC, hmi, hmj]
      · simp [omitPoint, hmC, hmi, hmj]

/-- Inserting one outside index and erasing the pivot changes the cover
indicator by the single free coordinate. -/
private theorem insert_erase_sub_omitPoint
    (C : Finset (Fin n))
    {j k : Fin n}
    (hj : j ∈ C)
    (hkC : k ∉ C) :
    cover_indicator ((insert k C).erase j) - omitPoint C j = Pi.single k (1 : ℝ) := by
  ext m
  by_cases hmk : m = k
  · subst hmk
    have hm_ne_j : m ≠ j := fun h ↦ hkC (h.symm ▸ hj)
    simp [cover_indicator, omitPoint, hkC, hm_ne_j]
  · by_cases hmj : m = j
    · subst hmj
      have hm_ne_k : m ≠ k := fun h ↦ hkC (h ▸ hj)
      simp [cover_indicator, omitPoint, hj, hm_ne_k]
    · by_cases hmC : m ∈ C
      · simp [cover_indicator, omitPoint, hmC, hmk, hmj]
      · simp [cover_indicator, omitPoint, hmC, hmk, hmj]

/-- Erasing two cover indices and inserting one outside extension index
isolates the corresponding basis-difference direction. -/
private theorem insert_erase_erase_sub_omitPoint
    (C : Finset (Fin n))
    {r s k : Fin n}
    (hr : r ∈ C)
    (hs : s ∈ C)
    (hrs : r ≠ s)
    (hkC : k ∉ C) :
    cover_indicator (((insert k C).erase r).erase s) - omitPoint C s =
      (Pi.single k (1 : ℝ) - Pi.single r 1 : Fin n → ℝ) := by
  -- Compare the two vectors coordinatewise on the inserted index, the two erased indices,
  -- and the untouched coordinates.
  ext m
  by_cases hmk : m = k
  · subst hmk
    have hm_ne_r : m ≠ r := fun h ↦ hkC (h.symm ▸ hr)
    have hm_ne_s : m ≠ s := fun h ↦ hkC (h.symm ▸ hs)
    simp [cover_indicator, omitPoint, hkC, hm_ne_r, hm_ne_s]
  · by_cases hmr : m = r
    · subst hmr
      have hm_ne_k : m ≠ k := by simpa using hmk
      have hm_ne_s : m ≠ s := hrs
      simp [cover_indicator, omitPoint, hr, hm_ne_k, hm_ne_s]
    · by_cases hms : m = s
      · subst hms
        have hm_ne_k : m ≠ k := by simpa using hmk
        have hm_ne_r : m ≠ r := by simpa [eq_comm] using hrs
        simp [cover_indicator, omitPoint, hs, hm_ne_k, hm_ne_r]
      · by_cases hmC : m ∈ C
        · simp [cover_indicator, omitPoint, hmC, hmk, hmr, hms]
        · simp [cover_indicator, omitPoint, hmC, hmk, hmr, hms]

/-- Inserting one outside index and erasing one cover index adds the
outside weight to the erased-cover sum. -/
private theorem sum_insert_erase
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    {j k : Fin n}
    (hj : j ∈ C)
    (hkC : k ∉ C) :
    ((insert k C).erase j).sum a = (C.erase j).sum a + a k := by
  have hkj : k ≠ j := fun h ↦ hkC (h ▸ hj)
  have hset : (insert k C).erase j = insert k (C.erase j) := by
    ext i
    by_cases hik : i = k
    · subst hik
      simp [Finset.mem_erase, hkC, hkj]
    · simp [Finset.mem_erase, hik]
  -- Normalize the support before evaluating the finite sum.
  rw [hset, Finset.sum_insert]
  · simp [add_comm]
  · simp [hkC]

/-- Inserting one outside index and erasing two distinct cover indices
adds the outside weight to the double-erased cover sum. -/
private theorem sum_insert_erase_erase
    (a : Fin n → ℕ)
    (C : Finset (Fin n))
    {r s k : Fin n}
    (hr : r ∈ C)
    (hs : s ∈ C)
    (hrs : r ≠ s)
    (hkC : k ∉ C) :
    (((insert k C).erase r).erase s).sum a = ((C.erase r).erase s).sum a + a k := by
  let _ := hrs
  have hkr : k ≠ r := fun h ↦ hkC (h ▸ hr)
  have hks : k ≠ s := fun h ↦ hkC (h ▸ hs)
  have hset : ((insert k C).erase r).erase s = insert k ((C.erase r).erase s) := by
    ext i
    by_cases hik : i = k
    · subst hik
      simp [Finset.mem_erase, hkC, hkr, hks]
    · simp [Finset.mem_erase, hik]
  -- Normalize the support before evaluating the finite sum.
  rw [hset, Finset.sum_insert]
  · simp [add_comm]
  · simp [hkC]

/-- The outside witness obtained by replacing `ℓ` with any later index
outside `E(C)` still lies on the exposed extended-cover face. -/
private theorem outsideWitness_mem_face
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ ℓ k : Fin n}
    (hj₁ : j₁ ∈ C)
    (hkE : k ∉ extend a C)
    (hℓ_out : ℓ ∉ extend a C)
    (hℓ_min : ∀ i : Fin n, i < ℓ → i ∈ extend a C)
    (hside₂ : ((insert ℓ C).erase j₁).sum a ≤ b) :
    cover_indicator ((insert k C).erase j₁) ∈ face a b C := by
  have hkC : k ∉ C := fun hkC ↦ hkE ((mem_extend_iff a C k).mpr (Or.inl hkC))
  have hℓC : ℓ ∉ C := fun hℓC ↦ hℓ_out ((mem_extend_iff a C ℓ).mpr (Or.inl hℓC))
  have hℓ_le_k : ℓ ≤ k := by
    exact le_of_not_gt fun hk_lt ↦ hkE (hℓ_min k hk_lt)
  have hweight : a k ≤ a ℓ := ha_desc hℓ_le_k
  have hsum_k :
      ((insert k C).erase j₁).sum a ≤ b := by
    have hside₂' : (C.erase j₁).sum a + a ℓ ≤ b := by
      simpa [sum_insert_erase a C hj₁ hℓC] using hside₂
    -- Replace the witness index `ℓ` by the no-heavier index `k`.
    simpa [sum_insert_erase a C hj₁ hkC] using
      (le_trans (Nat.add_le_add_left hweight _) hside₂')
  rw [mem_face_iff]
  refine ⟨ZeroOneKnapsack.coverIndicator_mem_polytope_of_sum_le a b _ hsum_k, ?_⟩
  have homit :
      cover_indicator (extend a C) ⬝ᵥ omitPoint C j₁ = cover_inequality_rhs C :=
    (mem_face_iff a b C (omitPoint C j₁)).mp
      (omitPoint_mem_face a b C hC hj₁) |>.2
  -- On the exposed support, replacing `ℓ` by another outside index does not change the sum.
  calc
    cover_indicator (extend a C) ⬝ᵥ cover_indicator ((insert k C).erase j₁)
        = (extend a C).sum (cover_indicator ((insert k C).erase j₁)) := by
            rw [indicator_dotProduct]
    _ = (extend a C).sum (omitPoint C j₁) := by
          refine Finset.sum_congr rfl ?_
          intro i hiE
          have hik : i ≠ k := fun hik ↦ hkE (hik ▸ hiE)
          simp [cover_indicator, omitPoint, Finset.mem_erase, hik]
    _ = cover_indicator (extend a C) ⬝ᵥ omitPoint C j₁ := by
          rw [indicator_dotProduct]
    _ = cover_inequality_rhs C := homit

/-- When `0 ∉ C`, replacing the inserted index `0` by any extension
index `k ∈ E(C) \ C` preserves face membership of the double-erase witness. -/
private theorem extensionWitness_mem_face_of_zero_not_mem
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    {j₁ j₂ k : Fin n}
    (h0C : (0 : Fin n) ∉ C)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hkE : k ∈ extend a C)
    (hkC : k ∉ C)
    (hside₁ : (((insert (0 : Fin n) C).erase j₁).erase j₂).sum a ≤ b) :
    cover_indicator (((insert k C).erase j₁).erase j₂) ∈ face a b C := by
  have hweight : a k ≤ a 0 := by
    exact ha_desc (show (0 : Fin n) ≤ k by exact Fin.zero_le _)
  have hsum_k :
      (((insert k C).erase j₁).erase j₂).sum a ≤ b := by
    have hside₁' : ((C.erase j₁).erase j₂).sum a + a 0 ≤ b := by
      simpa [sum_insert_erase_erase a C hj₁ hj₂ hj₁₂ h0C] using hside₁
    -- Replace the inserted zero index by the no-heavier extension index `k`.
    simpa [sum_insert_erase_erase a C hj₁ hj₂ hj₁₂ hkC] using
      (le_trans (Nat.add_le_add_left hweight _) hside₁')
  rw [mem_face_iff]
  refine ⟨ZeroOneKnapsack.coverIndicator_mem_polytope_of_sum_le a b _ hsum_k, ?_⟩
  have hsubset :
      (((insert k C).erase j₁).erase j₂) ⊆ extend a C := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hi_ne_j₂, hi_mem⟩
    rcases Finset.mem_erase.mp hi_mem with ⟨hi_ne_j₁, hi_mem'⟩
    rcases Finset.mem_insert.mp hi_mem' with rfl | hiC
    · exact hkE
    · exact (mem_extend_iff a C i).mpr (Or.inl hiC)
  have hcard :
      ((((insert k C).erase j₁).erase j₂).card : ℝ) = cover_inequality_rhs C := by
    have hj₁_insert : j₁ ∈ insert k C := by simp [hj₁]
    have hj₂_mem : j₂ ∈ (insert k C).erase j₁ := by
      simp [hj₂, show j₂ ≠ j₁ by exact fun h ↦ hj₁₂ h.symm]
    have hcard1 : ((insert k C).erase j₁).card = C.card := by
      rw [Finset.card_erase_of_mem hj₁_insert, Finset.card_insert_of_notMem hkC]
      simp
    have hcard_one_le : 1 ≤ C.card := Finset.one_le_card.mpr ⟨j₁, hj₁⟩
    calc
      ((((insert k C).erase j₁).erase j₂).card : ℝ)
          = ((((insert k C).erase j₁).card - 1 : ℕ) : ℝ) := by
              rw [Finset.card_erase_of_mem hj₂_mem]
      _ = ((C.card - 1 : ℕ) : ℝ) := by rw [hcard1]
      _ = cover_inequality_rhs C := by
              simp [cover_inequality_rhs_eq, Nat.cast_sub hcard_one_le]
  -- All coordinates of the witness lie inside `E(C)`, so the exposed sum is just its cardinality.
  calc
    cover_indicator (extend a C) ⬝ᵥ cover_indicator (((insert k C).erase j₁).erase j₂)
        = (extend a C).sum (cover_indicator (((insert k C).erase j₁).erase j₂)) := by
            rw [indicator_dotProduct]
    _ = (((insert k C).erase j₁).erase j₂).sum
          (cover_indicator (((insert k C).erase j₁).erase j₂)) := by
            symm
            exact Finset.sum_subset hsubset (by
              intro i hiE hiD
              simp [cover_indicator, hiD])
    _ = ((((insert k C).erase j₁).erase j₂).card : ℝ) := by
          calc
            (((insert k C).erase j₁).erase j₂).sum
                (cover_indicator (((insert k C).erase j₁).erase j₂)) =
              (((insert k C).erase j₁).erase j₂).sum (fun _ ↦ (1 : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [cover_indicator, hi]
            _ = ((((insert k C).erase j₁).erase j₂).card : ℝ) := by
                simp
    _ = cover_inequality_rhs C := hcard

/-- In the `0 ∈ C` branch, replacing the erased zero index by any
extension index preserves the cover weight because the extension index has the same weight as `0`.
-/
private theorem extensionWitness_sum_le_of_zero_mem
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ j₂ k : Fin n}
    (h0C : (0 : Fin n) ∈ C)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hkE : k ∈ extend a C)
    (hkC : k ∉ C) :
    (((insert k C).erase 0).erase (if j₁ = 0 then j₂ else j₁)).sum a ≤ b := by
  let σ : Fin n := if j₁ = 0 then j₂ else j₁
  have hσC : σ ∈ C := by
    by_cases hj₁_zero : j₁ = 0
    · simp [σ, hj₁_zero, hj₂]
    · simp [σ, hj₁_zero, hj₁]
  have hσ_ne_zero : σ ≠ 0 := by
    by_cases hj₁_zero : j₁ = 0
    · simpa [σ, hj₁_zero] using hj₁₂.symm
    · simp [σ, hj₁_zero]
  have hzero_ne_sigma : (0 : Fin n) ≠ σ := by
    intro h
    exact hσ_ne_zero h.symm
  have hk_eq_zero : a k = a 0 := by
    have hzero_le : a 0 ≤ a k := by
      rcases (mem_extend_iff a C k).mp hkE with (hkC' | ⟨_, hdom⟩)
      · exact (hkC hkC').elim
      · exact hdom 0 h0C
    have hk_le_zero : a k ≤ a 0 := ha_desc (Fin.zero_le _)
    exact le_antisymm hk_le_zero hzero_le
  have hswap :
      ((C.erase 0).erase σ) = ((C.erase σ).erase 0) := by
    ext i
    simp [Finset.mem_erase, and_left_comm]
  have hsum :
      (((insert k C).erase 0).erase σ).sum a = (C.erase σ).sum a := by
    have hdouble :
        (((insert k C).erase 0).erase σ).sum a = ((C.erase 0).erase σ).sum a + a k := by
      simpa [σ] using
        sum_insert_erase_erase a C h0C hσC hzero_ne_sigma hkC
    have hzero_mem : (0 : Fin n) ∈ C.erase σ := by
      simp [Finset.mem_erase, h0C, hzero_ne_sigma]
    have herase :
        ((C.erase σ).erase 0).sum a + a 0 = (C.erase σ).sum a := by
      simpa [add_comm] using (Finset.sum_erase_add (s := C.erase σ) (f := a) hzero_mem)
    calc
      (((insert k C).erase 0).erase σ).sum a = ((C.erase 0).erase σ).sum a + a k := hdouble
      _ = ((C.erase σ).erase 0).sum a + a 0 := by rw [hswap, hk_eq_zero]
      _ = (C.erase σ).sum a := herase
  -- Reduce the inserted witness to the feasible erased cover.
  rw [hsum]
  exact hC.erase_sum_le σ hσC

/-- When `0 ∈ C`, replacing the zero cover index by an equal-weight
extension index preserves face membership of the corresponding double-erase witness. -/
private theorem extensionWitness_mem_face_of_zero_mem
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ j₂ k : Fin n}
    (h0C : (0 : Fin n) ∈ C)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hkE : k ∈ extend a C)
    (hkC : k ∉ C) :
    cover_indicator (((insert k C).erase 0).erase (if j₁ = 0 then j₂ else j₁)) ∈
      face a b C := by
  let σ : Fin n := if j₁ = 0 then j₂ else j₁
  have hσC : σ ∈ C := by
    by_cases hj₁_zero : j₁ = 0
    · simp [σ, hj₁_zero, hj₂]
    · simp [σ, hj₁_zero, hj₁]
  have hσ_ne_zero : σ ≠ 0 := by
    by_cases hj₁_zero : j₁ = 0
    · simpa [σ, hj₁_zero] using hj₁₂.symm
    · simp [σ, hj₁_zero]
  have hzero_ne_sigma : (0 : Fin n) ≠ σ := by
    intro h
    exact hσ_ne_zero h.symm
  have hsum_k :
      (((insert k C).erase 0).erase σ).sum a ≤ b :=
    extensionWitness_sum_le_of_zero_mem a b ha_desc C hC h0C hj₁ hj₂ hj₁₂ hkE hkC
  rw [mem_face_iff]
  refine ⟨ZeroOneKnapsack.coverIndicator_mem_polytope_of_sum_le a b _ hsum_k, ?_⟩
  have hsubset :
      (((insert k C).erase 0).erase σ) ⊆ extend a C := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hi_ne_sigma, hi_mem⟩
    rcases Finset.mem_erase.mp hi_mem with ⟨hi_ne_zero, hi_mem'⟩
    rcases Finset.mem_insert.mp hi_mem' with rfl | hiC
    · exact hkE
    · exact (mem_extend_iff a C i).mpr (Or.inl hiC)
  have hcard :
      ((((insert k C).erase 0).erase σ).card : ℝ) = cover_inequality_rhs C := by
    have hσ_mem : σ ∈ (insert k C).erase 0 := by
      simp [Finset.mem_erase, hσ_ne_zero, hσC]
    have hcard1 : ((insert k C).erase 0).card = C.card := by
      rw [Finset.card_erase_of_mem]
      · rw [Finset.card_insert_of_notMem hkC]
        simp
      · simp [h0C]
    have hcard_one_le : 1 ≤ C.card := Finset.one_le_card.mpr ⟨0, h0C⟩
    calc
      ((((insert k C).erase 0).erase σ).card : ℝ)
          = ((((insert k C).erase 0).card - 1 : ℕ) : ℝ) := by
              rw [Finset.card_erase_of_mem hσ_mem]
      _ = ((C.card - 1 : ℕ) : ℝ) := by rw [hcard1]
      _ = cover_inequality_rhs C := by
              simp [cover_inequality_rhs_eq, Nat.cast_sub hcard_one_le]
  -- Every support index of the witness lies in `E(C)`, so the exposed sum is its support size.
  calc
    cover_indicator (extend a C) ⬝ᵥ cover_indicator (((insert k C).erase 0).erase σ)
        = (extend a C).sum (cover_indicator (((insert k C).erase 0).erase σ)) := by
            rw [indicator_dotProduct]
    _ =
        (((insert k C).erase 0).erase σ).sum
          (cover_indicator (((insert k C).erase 0).erase σ)) := by
          symm
          exact Finset.sum_subset hsubset (by
            intro i hiE hiD
            simp [cover_indicator, hiD])
    _ = ((((insert k C).erase 0).erase σ).card : ℝ) := by
          calc
            (((insert k C).erase 0).erase σ).sum
                (cover_indicator (((insert k C).erase 0).erase σ)) =
              (((insert k C).erase 0).erase σ).sum (fun _ ↦ (1 : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [cover_indicator, hi]
            _ = ((((insert k C).erase 0).erase σ).card : ℝ) := by
                simp
    _ = cover_inequality_rhs C := hcard

/-- Every non-pivot cover index contributes the basis difference
`e_j - e_j₁` to the face direction. -/
private theorem coverDirection_mem
    (a : Fin n → ℕ)
    (b : ℕ)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ j : Fin n}
    (hj₁ : j₁ ∈ C)
    (hj : j ∈ C)
    (hj_ne : j ≠ j₁) :
    (Pi.single j (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ) ∈
      (affineSpan ℝ (face a b C)).direction := by
  have hj₁_aff :
      omitPoint C j₁ ∈ affineSpan ℝ (face a b C) := by
    exact mem_affineSpan ℝ (omitPoint_mem_face a b C hC hj₁)
  have hj_aff :
      omitPoint C j ∈ affineSpan ℝ (face a b C) := by
    exact mem_affineSpan ℝ (omitPoint_mem_face a b C hC hj)
  -- Comparing the two omit-one points isolates the desired cover basis difference.
  simpa [omitPoint_sub_omitPoint C hj₁ hj hj_ne.symm] using
    (AffineSubspace.vsub_mem_direction hj₁_aff hj_aff)

/-- A feasible outside witness yields the free coordinate direction
`e_k`. -/
private theorem outsideDirection_mem
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ ℓ k : Fin n}
    (hj₁ : j₁ ∈ C)
    (hkE : k ∉ extend a C)
    (hℓ_out : ℓ ∉ extend a C)
    (hℓ_min : ∀ i : Fin n, i < ℓ → i ∈ extend a C)
    (hside₂ : ((insert ℓ C).erase j₁).sum a ≤ b) :
    (Pi.single k (1 : ℝ) : Fin n → ℝ) ∈
      (affineSpan ℝ (face a b C)).direction := by
  have hkC : k ∉ C := fun hkC ↦ hkE ((mem_extend_iff a C k).mpr (Or.inl hkC))
  have hwitness :
      cover_indicator ((insert k C).erase j₁) ∈ face a b C :=
    outsideWitness_mem_face a b ha_desc C hC hj₁ hkE hℓ_out hℓ_min hside₂
  have hwitness_aff :
      cover_indicator ((insert k C).erase j₁) ∈ affineSpan ℝ (face a b C) := by
    exact mem_affineSpan ℝ hwitness
  have homit_aff :
      omitPoint C j₁ ∈ affineSpan ℝ (face a b C) := by
    exact mem_affineSpan ℝ (omitPoint_mem_face a b C hC hj₁)
  -- Subtract the outside witness from the omit-one cover point to isolate `e_k`.
  simpa [insert_erase_sub_omitPoint C hj₁ hkC] using
    (AffineSubspace.vsub_mem_direction hwitness_aff homit_aff)

/-- Every extension index outside the cover contributes a basis
difference direction anchored at `j₁`. -/
private theorem extensionDirection_mem
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    {j₁ j₂ k : Fin n}
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hkE : k ∈ extend a C)
    (hkC : k ∉ C)
    (hside₁ : (((insert (0 : Fin n) C).erase j₁).erase j₂).sum a ≤ b) :
    (Pi.single k (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ) ∈
      (affineSpan ℝ (face a b C)).direction := by
  by_cases h0C : (0 : Fin n) ∉ C
  · have hwitness :
        cover_indicator (((insert k C).erase j₁).erase j₂) ∈ face a b C :=
      extensionWitness_mem_face_of_zero_not_mem
        a b ha_desc C h0C hj₁ hj₂ hj₁₂ hkE hkC hside₁
    have hwitness_aff :
        cover_indicator (((insert k C).erase j₁).erase j₂) ∈
          affineSpan ℝ (face a b C) := by
      exact mem_affineSpan ℝ hwitness
    have homit_aff :
        omitPoint C j₂ ∈ affineSpan ℝ (face a b C) := by
      exact mem_affineSpan ℝ (omitPoint_mem_face a b C hC hj₂)
    -- Subtract the double-erase witness from the omit-one cover point to isolate `e_k - e_j₁`.
    simpa [insert_erase_erase_sub_omitPoint C hj₁ hj₂ hj₁₂ hkC] using
      (AffineSubspace.vsub_mem_direction hwitness_aff homit_aff)
  · have h0C : (0 : Fin n) ∈ C := by simpa using h0C
    let σ : Fin n := if j₁ = 0 then j₂ else j₁
    have hσC : σ ∈ C := by
      by_cases hj₁_zero : j₁ = 0
      · simp [σ, hj₁_zero, hj₂]
      · simp [σ, hj₁_zero, hj₁]
    have hσ_ne_zero : σ ≠ 0 := by
      by_cases hj₁_zero : j₁ = 0
      · simpa [σ, hj₁_zero] using hj₁₂.symm
      · simp [σ, hj₁_zero]
    have hzero_ne_sigma : (0 : Fin n) ≠ σ := by
      intro h
      exact hσ_ne_zero h.symm
    have hwitness :
        cover_indicator (((insert k C).erase 0).erase σ) ∈ face a b C :=
      extensionWitness_mem_face_of_zero_mem
        a b ha_desc C hC h0C hj₁ hj₂ hj₁₂ hkE hkC
    have hwitness_aff :
        cover_indicator (((insert k C).erase 0).erase σ) ∈
          affineSpan ℝ (face a b C) := by
      exact mem_affineSpan ℝ hwitness
    have homit_aff :
        omitPoint C σ ∈ affineSpan ℝ (face a b C) := by
      exact mem_affineSpan ℝ (omitPoint_mem_face a b C hC hσC)
    have hbase :
        (Pi.single k (1 : ℝ) - Pi.single (0 : Fin n) 1 : Fin n → ℝ) ∈
          (affineSpan ℝ (face a b C)).direction := by
      -- Subtract the zero-branch extension witness from the matching omit-one cover point.
      simpa [σ, insert_erase_erase_sub_omitPoint C h0C hσC
        hzero_ne_sigma hkC] using
        (AffineSubspace.vsub_mem_direction hwitness_aff homit_aff)
    by_cases hj₁_zero : j₁ = 0
    · subst j₁
      simpa using hbase
    · have hcover :
          (Pi.single (0 : Fin n) (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ) ∈
            (affineSpan ℝ (face a b C)).direction :=
        coverDirection_mem a b C hC hj₁ h0C (by
          intro h
          exact hj₁_zero h.symm)
      have hadd :
          ((Pi.single k (1 : ℝ) - Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
              (Pi.single (0 : Fin n) (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ)) ∈
            (affineSpan ℝ (face a b C)).direction :=
        Submodule.add_mem _ hbase hcover
      have hrewrite :
          ((Pi.single k (1 : ℝ) - Pi.single (0 : Fin n) 1 : Fin n → ℝ) +
              (Pi.single (0 : Fin n) (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ)) =
            (Pi.single k (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ) := by
        ext i
        simp [Pi.single_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      simpa [hrewrite] using hadd

/-- The kernel of the exposed extended-cover functional is already
spanned by the explicit cover, extension, and outside directions. -/
private theorem ker_le_face_direction
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (j₁ j₂ ℓ : Fin n)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hℓ_out : ℓ ∉ extend a C)
    (hℓ_min : ∀ i : Fin n, i < ℓ → i ∈ extend a C)
    (hside₁ : (((insert (0 : Fin n) C).erase j₁).erase j₂).sum a ≤ b)
    (hside₂ : ((insert ℓ C).erase j₁).sum a ≤ b) :
    LinearMap.ker (dotProductStrongDual (cover_indicator (extend a C))).toLinearMap ≤
      (affineSpan ℝ (face a b C)).direction := by
  let E : Finset (Fin n) := extend a C
  let D : Submodule ℝ (Fin n → ℝ) := (affineSpan ℝ (face a b C)).direction
  intro x hx
  have hj₁E : j₁ ∈ E := by
    simpa [E] using (mem_extend_iff a C j₁).mpr (Or.inl hj₁)
  have hxsum : E.sum x = 0 := by
    have hxker : ((dotProductStrongDual (cover_indicator E)).toLinearMap) x = 0 :=
      LinearMap.mem_ker.mp hx
    -- Rewrite kernel membership as the exposed support sum vanishing.
    calc
      E.sum x = cover_indicator E ⬝ᵥ x := by
        symm
        simp [E, indicator_dotProduct]
      _ = ((dotProductStrongDual (cover_indicator E)).toLinearMap) x := by
        simp [dotProductStrongDual_apply]
      _ = 0 := hxker
  have hdecomp :
      x =
        Finset.sum (E.erase j₁) (fun i ↦ x i • (Pi.single i (1 : ℝ) - Pi.single j₁ 1)) +
          Finset.sum (Finset.univ \ E) (fun i ↦ x i • Pi.single i 1) := by
    simpa [E] using Finset.eq_sum_smul_single_sub_add_sum_smul_single E hj₁E x hxsum
  have hinside_mem :
      Finset.sum (E.erase j₁) (fun i ↦ x i • (Pi.single i (1 : ℝ) - Pi.single j₁ 1)) ∈ D := by
    -- Inside `E(C)`, each anchored basis difference is either a cover direction or an
    -- extension direction.
    refine Submodule.sum_mem D ?_
    intro i hi
    have hi_ne_j₁ : i ≠ j₁ := (Finset.mem_erase.mp hi).1
    have hiE : i ∈ E := (Finset.mem_erase.mp hi).2
    have hgenerator :
        (Pi.single i (1 : ℝ) - Pi.single j₁ 1 : Fin n → ℝ) ∈ D := by
      by_cases hiC : i ∈ C
      · exact coverDirection_mem a b C hC hj₁ hiC hi_ne_j₁
      · exact extensionDirection_mem
          a b ha_desc C hC hj₁ hj₂ hj₁₂ (by simpa [E] using hiE) hiC hside₁
    exact Submodule.smul_mem D (x i) hgenerator
  have houtside_mem :
      Finset.sum (Finset.univ \ E) (fun i ↦ x i • Pi.single i 1) ∈ D := by
    -- Outside `E(C)`, the free coordinates are exactly the outside directions already packaged.
    refine Submodule.sum_mem D ?_
    intro i hi
    have hiE : i ∉ extend a C := by
      simpa [E] using (Finset.mem_sdiff.mp hi).2
    exact Submodule.smul_mem D (x i)
      (outsideDirection_mem a b ha_desc C hC hj₁ hiE hℓ_out hℓ_min hside₂)
  have hxmem : x ∈ D := by
    -- Assemble the kernel vector from the inside and outside generators.
    rw [hdecomp]
    exact Submodule.add_mem D hinside_mem houtside_mem
  simpa [D] using hxmem

/-- For a minimal cover with positive, antitone weights bounded by capacity, the direction of
the extended-cover equality face has dimension `n - 1` if the double-erasure witness at zero and
the replacement witness at the least outside index are both feasible. -/
theorem face_finrank
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_pos : ∀ j, 0 < a j)
    (ha_le_b : ∀ j, a j ≤ b)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (j₁ j₂ ℓ : Fin n)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hℓ_out : ℓ ∉ extend a C)
    (hℓ_min : ∀ i : Fin n, i < ℓ → i ∈ extend a C)
    (hside₁ : (((insert (0 : Fin n) C).erase j₁).erase j₂).sum a ≤ b)
    (hside₂ : ((insert ℓ C).erase j₁).sum a ≤ b) :
    Module.finrank ℝ (affineSpan ℝ (face a b C)).direction = n - 1 := by
  let _ := ha_pos
  let _ := ha_le_b
  let E : Finset (Fin n) := extend a C
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (dotProductStrongDual (cover_indicator E)).toLinearMap
  have hdir_le :
      (affineSpan ℝ (face a b C)).direction ≤ LinearMap.ker L := by
    -- Every point on the equality face lies on the same exposed level set.
    simpa [L, E] using
      direction_le_dotProduct_ker
        (F := face a b C)
        (c := cover_indicator E)
        (x₀ := omitPoint C j₁)
        (δ := cover_inequality_rhs C)
        (omitPoint_mem_face a b C hC hj₁)
        (by
          intro x hx
          exact (mem_face_iff a b C x).mp hx |>.2)
  have hker_le :
      LinearMap.ker L ≤ (affineSpan ℝ (face a b C)).direction := by
    -- The witness directions generate the kernel.
    simpa [L, E] using
      ker_le_face_direction
        a b ha_desc C hC j₁ j₂ ℓ hj₁ hj₂ hj₁₂ hℓ_out hℓ_min hside₁ hside₂
  have hdir_eq :
      (affineSpan ℝ (face a b C)).direction = LinearMap.ker L :=
    le_antisymm hdir_le hker_le
  have hj₁E : j₁ ∈ E := by
    simpa [E] using (mem_extend_iff a C j₁).mpr (Or.inl hj₁)
  have hEval : L (Pi.single j₁ (1 : ℝ)) = 1 := by
    -- Evaluating on the pivot unit vector shows that the exposing functional is nonzero.
    calc
      L (Pi.single j₁ (1 : ℝ)) = cover_indicator E ⬝ᵥ Pi.single j₁ (1 : ℝ) := by
        simp [L, dotProductStrongDual_apply]
      _ = E.sum (Pi.single j₁ (1 : ℝ)) := by
        simpa using (coverIndicator_dot_eq_sum E (Pi.single j₁ (1 : ℝ)))
      _ = 1 := by
        simp [E, hj₁E]
  have hL_ne : L ≠ 0 := by
    intro hzero
    have hEvalZero : L (Pi.single j₁ (1 : ℝ)) = 0 := by
      simp [hzero]
    have : (1 : ℝ) = 0 := by
      rw [← hEval, hEvalZero]
    norm_num at this
  rw [hdir_eq]
  simpa [L] using finrank_ker_eq_sub_one (L := L) hL_ne

/-- For positive, antitone weights bounded by capacity and a minimal cover C, the
extended-cover inequality defines a facet if the double-erasure witness at index zero and
the replacement witness at the least outside index are both feasible. -/
theorem isFacet
    [NeZero n]
    (a : Fin n → ℕ)
    (b : ℕ)
    (ha_pos : ∀ j, 0 < a j)
    (ha_le_b : ∀ j, a j ≤ b)
    (ha_desc : Antitone a)
    (C : Finset (Fin n))
    (hC : IsMinimalKnapsackCover a b C)
    (j₁ j₂ ℓ : Fin n)
    (hj₁ : j₁ ∈ C)
    (hj₂ : j₂ ∈ C)
    (hj₁₂ : j₁ ≠ j₂)
    (hℓ_out : ℓ ∉ extend a C)
    (hℓ_min : ∀ i : Fin n, i < ℓ → i ∈ extend a C)
    (hside₁ : (((insert (0 : Fin n) C).erase j₁).erase j₂).sum a ≤ b)
    (hside₂ : ((insert ℓ C).erase j₁).sum a ≤ b) :
    IsFacetOf
      (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
      (face a b C) := by
  have hnonempty : (face a b C).Nonempty := by
    -- The omit-one cover point is a tight witness for the extended cover face.
    exact ⟨omitPoint C j₁, omitPoint_mem_face a b C hC hj₁⟩
  have hvalid :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
        (cover_indicator (extend a C))
        (cover_inequality_rhs C) :=
    valid_inequality a b ha_pos ha_le_b ha_desc C hC
  have hexposed :
      IsExposed ℝ
        (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
        (face a b C) := by
    -- The extended cover face is the equality face of the valid inequality above.
    simpa [face] using isExposed_face_set_of_valid_inequality hvalid
  rw [isFacetOf_iff]
  refine ⟨hnonempty, hexposed, ?_⟩
  -- The remaining codimension-one count is delegated to the explicit rank lemmas.
  rw [face_finrank a b ha_pos ha_le_b ha_desc C hC j₁ j₂ ℓ hj₁ hj₂ hj₁₂
    hℓ_out hℓ_min hside₁ hside₂, ambient_finrank a b ha_le_b]
  omega

end ExtendedKnapsackCover
