/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace.Facet
public import ReasLib.Optimization.IntegerProgramming.ZeroOneKnapsackPolytope
import ReasLib.LinearAlgebra.Matrix.DotProduct
import ReasLib.Optimization.IntegerProgramming.KnapsackCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coordinate facets of the binary knapsack polytope

If each item fits individually, every coordinate lower bound `x j ≥ 0`
defines a facet. The upper bound `x j ≤ 1` defines a facet exactly when item
`j` fits together with every other item. When a pair is infeasible, the face
`x j = 1` is contained in the zero-coordinate face for the other item.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

open scoped Matrix

@[expose] public section

namespace ZeroOneKnapsack

variable {n : ℕ}

/-- The coefficient vector of the coordinate lower bound `x_j ≥ 0`, written as `-x_j ≤ 0`. -/
def lowerCoeff
    (j : Fin n) : Fin n → ℝ :=
  -Pi.single j 1

/-- The lower-bound coefficient vector has value `-1` at the distinguished coordinate. -/
@[simp] theorem lowerCoeff_apply_self
    (j : Fin n) :
    lowerCoeff j j = -1 := by
  simp [lowerCoeff]

/-- The lower-bound coefficient vector vanishes away from the distinguished coordinate. -/
@[simp] theorem lowerCoeff_apply_of_ne
    {j k : Fin n} (hk : k ≠ j) :
    lowerCoeff j k = 0 := by
  simp [lowerCoeff, hk]

/-- The lower-bound coefficient vector evaluates on `x` as `-x j`. -/
@[simp] theorem lowerCoeff_dotProduct
    (j : Fin n) (x : Fin n → ℝ) :
    lowerCoeff j ⬝ᵥ x = -x j := by
  simp [lowerCoeff]

/-- The equality face cut out by `x_j ≥ 0` is the coordinate face `x_j = 0`. -/
def zeroFace
    (a : Fin n → ℕ) (b : ℕ) (j : Fin n) : Set (Fin n → ℝ) :=
  face_set
    (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
    (lowerCoeff j)
    0

/-- Membership in `zeroFace a b j` means belonging to the knapsack
polytope and having `j`th coordinate equal to `0`. -/
theorem mem_zeroFace_iff
    {a : Fin n → ℕ} {b : ℕ} {j : Fin n} {x : Fin n → ℝ} :
    x ∈ zeroFace a b j ↔
      x ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) ∧ x j = 0 := by
  rw [zeroFace, mem_face_set_iff,
    lowerCoeff_dotProduct]
  constructor
  · rintro ⟨hxP, hxeq⟩
    refine ⟨hxP, ?_⟩
    have hxj' := congrArg Neg.neg hxeq
    simpa using hxj'
  · rintro ⟨hxP, hxj⟩
    refine ⟨hxP, ?_⟩
    simp [hxj]

/-- The coefficient vector of the coordinate upper bound `x_j ≤ 1`. -/
def upperCoeff
    (j : Fin n) : Fin n → ℝ :=
  Pi.single j 1

/-- The upper-bound coefficient vector has value `1` at the distinguished coordinate. -/
@[simp] theorem upperCoeff_apply_self
    (j : Fin n) :
    upperCoeff j j = 1 := by
  simp [upperCoeff]

/-- The upper-bound coefficient vector vanishes away from the distinguished coordinate. -/
@[simp] theorem upperCoeff_apply_of_ne
    {j k : Fin n} (hk : k ≠ j) :
    upperCoeff j k = 0 := by
  simp [upperCoeff, hk]

/-- The upper-bound coefficient vector evaluates on `x` as `x j`. -/
@[simp] theorem upperCoeff_dotProduct
    (j : Fin n) (x : Fin n → ℝ) :
    upperCoeff j ⬝ᵥ x = x j := by
  simp [upperCoeff]

/-- The equality face cut out by `x_j ≤ 1` is the coordinate face `x_j = 1`. -/
def oneFace
    (a : Fin n → ℕ) (b : ℕ) (j : Fin n) : Set (Fin n → ℝ) :=
  face_set
    (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
    (upperCoeff j)
    1

/-- Membership in `oneFace a b j` means belonging to the knapsack
polytope and having `j`th coordinate equal to `1`. -/
theorem mem_oneFace_iff
    {a : Fin n → ℕ} {b : ℕ} {j : Fin n} {x : Fin n → ℝ} :
    x ∈ oneFace a b j ↔
      x ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) ∧ x j = 1 := by
  rw [oneFace, mem_face_set_iff,
    upperCoeff_dotProduct]

/-- If the pair `{i,j}` is infeasible, then every point of the knapsack
polytope satisfies `x i + x j ≤ 1`. -/
lemma coord_sum_le_one_of_pair_infeasible
    (a : Fin n → ℕ) (b : ℕ) {i j : Fin n} (hij : i ≠ j)
    (hpair : ¬ a i + a j ≤ b)
    {x : Fin n → ℝ}
    (hx : x ∈ zero_one_knapsack_polytope (fun k ↦ (a k : ℝ)) (b : ℝ)) :
    x i + x j ≤ 1 := by
  have hcover : IsKnapsackCover a b {i, j} := by
    apply (isKnapsackCover_iff a b {i, j}).mpr
    simpa only [Finset.sum_pair hij] using lt_of_not_ge hpair
  have hvalid := is_valid_inequality_iff.mp
    (coverInequality_validOnKnapsackPolytope a b {i, j} hcover) hx
  have hcard : ({i, j} : Finset (Fin n)).card = 2 := by
    have hi : i ∉ ({j} : Finset (Fin n)) := by simpa using hij
    rw [Finset.card_insert_of_notMem hi, Finset.card_singleton]
  rw [coverIndicator_dot_eq_sum, Finset.sum_pair hij, cover_inequality_rhs_eq, hcard] at hvalid
  norm_num at hvalid
  exact hvalid

/-- If every item fits individually, any proper face of the knapsack polytope
containing the coordinate-zero face equals it. -/
lemma eq_zeroFace_of_subset_proper_face
    (a : Fin n → ℕ) (b : ℕ) (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) {G : Set (Fin n → ℝ)}
    (hG : is_proper_face (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)) G)
    (hsubset : zeroFace a b j ⊆ G) :
    G = zeroFace a b j := by
  let P := zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)
  rcases (is_proper_face_iff.mp hG) with ⟨hG_exposed, hG_nonempty, hG_ssubset⟩
  rcases hG_exposed.exists_eq_face_set_of_nonempty hG_nonempty with
    ⟨d, β, _hvalidG, hG_eq⟩
  have hzeroP : (0 : Fin n → ℝ) ∈ P := by
    simpa [P] using zero_mem_zero_one_knapsack_polytope
      (fun i ↦ (a i : ℝ)) (show (0 : ℝ) ≤ b by exact_mod_cast Nat.zero_le b)
  have hzeroFace : (0 : Fin n → ℝ) ∈ zeroFace a b j := by
    exact (mem_zeroFace_iff).2 ⟨hzeroP, by simp⟩
  have hzeroG : (0 : Fin n → ℝ) ∈ face_set P d β := by
    simpa [hG_eq] using hsubset hzeroFace
  have hβ_zero : β = 0 := by
    -- The origin lies in the containing face, so the right-hand side is zero.
    have hzeroEq : d ⬝ᵥ (0 : Fin n → ℝ) = β := (mem_face_set_iff.mp hzeroG).2
    simpa using hzeroEq.symm
  have hsupport : ∀ i : Fin n, i ≠ j → d i = 0 := by
    intro i hij
    have hsingleP : Pi.single i (1 : ℝ) ∈ P := by
      exact single_one_mem_zero_one_knapsack_polytope
        (fun k ↦ (a k : ℝ)) i
        (not_mem_overweight_of_all_le a b ha_le_b i)
    have hsingleFace : Pi.single i (1 : ℝ) ∈ zeroFace a b j := by
      exact (mem_zeroFace_iff).2 ⟨hsingleP, by simp [hij]⟩
    have hsingleG : Pi.single i (1 : ℝ) ∈ face_set P d β := by
      simpa [hG_eq] using hsubset hsingleFace
    have hdi_eq_beta : d i = β := by
      have hEq : d ⬝ᵥ Pi.single i (1 : ℝ) = β := (mem_face_set_iff.mp hsingleG).2
      simpa using hEq
    rw [hβ_zero] at hdi_eq_beta
    exact hdi_eq_beta
  have hdj_ne : d j ≠ 0 := by
    intro hdj_zero
    have hd_zero : d = 0 := by
      funext i
      by_cases hij : i = j
      · subst hij
        exact hdj_zero
      · exact hsupport i hij
    have hface_eq_P : face_set P d β = P := by
      ext x
      rw [mem_face_set_iff]
      constructor
      · intro hx
        exact hx.1
      · intro hx
        refine ⟨hx, ?_⟩
        simp [hd_zero, hβ_zero]
    exact hG_ssubset.ne (hG_eq.trans hface_eq_P)
  apply Set.Subset.antisymm
  · intro x hxG
    have hxG' : x ∈ face_set P d β := by
      simpa [hG_eq] using hxG
    have hxj_zero : x j = 0 := by
      -- After normalizing the exposing functional, the face equation forces `x j = 0`.
      have hxEq : d j * x j = 0 := by
        calc
          d j * x j = d ⬝ᵥ x := by
            symm
            exact dotProduct_eq_mul_of_single_coordinate j d x hsupport
          _ = β := (mem_face_set_iff.mp hxG').2
          _ = 0 := hβ_zero
      have hxEq' : d j * x j = d j * 0 := by
        simpa using hxEq
      exact (mul_left_cancel₀ hdj_ne hxEq')
    exact (mem_zeroFace_iff).2
      ⟨(mem_face_set_iff.mp hxG').1, hxj_zero⟩
  · intro x hxFace
    rcases (mem_zeroFace_iff.mp hxFace) with ⟨hxP, hxj_zero⟩
    -- Conversely, `x j = 0` makes the exposed-face equation automatic.
    have hxG' : x ∈ face_set P d β := by
      refine (mem_face_set_iff).2 ⟨hxP, ?_⟩
      calc
        d ⬝ᵥ x = d j * x j := dotProduct_eq_mul_of_single_coordinate j d x hsupport
        _ = d j * 0 := by rw [hxj_zero]
        _ = 0 := by simp
        _ = β := hβ_zero.symm
    simpa [hG_eq] using hxG'

/-- If every item fits individually and every distinct item fits jointly with item `j`,
any proper face of the knapsack polytope containing the coordinate-one face equals it. -/
lemma eq_oneFace_of_subset_proper_face
    (a : Fin n → ℕ) (b : ℕ) (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) (hpairwise : ∀ i : Fin n, i ≠ j → a i + a j ≤ b)
    {G : Set (Fin n → ℝ)}
    (hG : is_proper_face (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)) G)
    (hsubset : oneFace a b j ⊆ G) :
    G = oneFace a b j := by
  let P := zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)
  rcases (is_proper_face_iff.mp hG) with ⟨hG_exposed, hG_nonempty, hG_ssubset⟩
  rcases hG_exposed.exists_eq_face_set_of_nonempty hG_nonempty with
    ⟨d, β, _hvalidG, hG_eq⟩
  have hsinglejP : Pi.single j (1 : ℝ) ∈ P := by
    exact single_one_mem_zero_one_knapsack_polytope
      (fun i ↦ (a i : ℝ)) j
      (not_mem_overweight_of_all_le a b ha_le_b j)
  have hsinglejFace : Pi.single j (1 : ℝ) ∈ oneFace a b j := by
    exact (mem_oneFace_iff).2 ⟨hsinglejP, by simp⟩
  have hsinglejG : Pi.single j (1 : ℝ) ∈ face_set P d β := by
    simpa [hG_eq] using hsubset hsinglejFace
  have hβ_eq : β = d j := by
    -- The singleton on coordinate `j` fixes the exposed-face right-hand side.
    have hEq : d ⬝ᵥ Pi.single j (1 : ℝ) = β := (mem_face_set_iff.mp hsinglejG).2
    symm
    simpa using hEq
  have hsupport : ∀ i : Fin n, i ≠ j → d i = 0 := by
    intro i hij
    have hpairP :
        Pi.single i (1 : ℝ) + Pi.single j 1 ∈ P := by
      exact add_single_mem_polytope a b hij (hpairwise i hij)
    have hpairFace :
        Pi.single i (1 : ℝ) + Pi.single j 1 ∈ oneFace a b j := by
      exact (mem_oneFace_iff).2 ⟨hpairP, by simp [hij]⟩
    have hpairG :
        Pi.single i (1 : ℝ) + Pi.single j 1 ∈ face_set P d β := by
      simpa [hG_eq] using hsubset hpairFace
    have hpairEq : d i + d j = β := by
      have hEq :
          d ⬝ᵥ (Pi.single i (1 : ℝ) + Pi.single j 1) = β :=
        (mem_face_set_iff.mp hpairG).2
      simpa [dotProduct_add] using hEq
    linarith [hpairEq, hβ_eq]
  have hdj_ne : d j ≠ 0 := by
    intro hdj_zero
    have hd_zero : d = 0 := by
      funext i
      by_cases hij : i = j
      · subst hij
        exact hdj_zero
      · exact hsupport i hij
    have hface_eq_P : face_set P d β = P := by
      ext x
      rw [mem_face_set_iff]
      constructor
      · intro hx
        exact hx.1
      · intro hx
        refine ⟨hx, ?_⟩
        simp [hd_zero, hβ_eq]
    exact hG_ssubset.ne (hG_eq.trans hface_eq_P)
  apply Set.Subset.antisymm
  · intro x hxG
    have hxG' : x ∈ face_set P d β := by
      simpa [hG_eq] using hxG
    have hxj_one : x j = 1 := by
      -- After support normalization, the exposed-face equation becomes `d j * x j = d j`.
      have hxEq : d j * x j = d j := by
        calc
          d j * x j = d ⬝ᵥ x := by
            symm
            exact dotProduct_eq_mul_of_single_coordinate j d x hsupport
          _ = β := (mem_face_set_iff.mp hxG').2
          _ = d j := hβ_eq
      have hxEq' : d j * x j = d j * 1 := by
        simpa using hxEq
      exact (mul_left_cancel₀ hdj_ne hxEq')
    exact (mem_oneFace_iff).2
      ⟨(mem_face_set_iff.mp hxG').1, hxj_one⟩
  · intro x hxFace
    rcases (mem_oneFace_iff.mp hxFace) with ⟨hxP, hxj_one⟩
    -- Conversely, points with `x j = 1` satisfy the exposed-face equation.
    have hxG' : x ∈ face_set P d β := by
      refine (mem_face_set_iff).2 ⟨hxP, ?_⟩
      calc
        d ⬝ᵥ x = d j * x j := dotProduct_eq_mul_of_single_coordinate j d x hsupport
        _ = d j * 1 := by rw [hxj_one]
        _ = d j := by simp
        _ = β := hβ_eq.symm
    simpa [hG_eq] using hxG'

/-- If some pair `{i,j}` is infeasible, then every point on the
coordinate-one face for `j` also lies on the coordinate-zero face for `i`. -/
lemma oneFace_subset_zeroFace_of_pair_infeasible
    (a : Fin n → ℕ) (b : ℕ) {i j : Fin n} (hij : i ≠ j)
    (hpair : ¬ a i + a j ≤ b) :
    oneFace a b j ⊆
      zeroFace a b i := by
  intro x hxFace
  rcases (mem_oneFace_iff.mp hxFace) with ⟨hxP, hxj_one⟩
  have hsum_le : x i + x j ≤ 1 :=
    coord_sum_le_one_of_pair_infeasible a b hij hpair hxP
  have hxi_nonneg : 0 ≤ x i := (coord_bounds hxP i).1
  have hxi_zero : x i = 0 := by
    -- The valid inequality and the face equation force the remaining coordinate to vanish.
    linarith [hsum_le, hxj_one, hxi_nonneg]
  exact (mem_zeroFace_iff).2 ⟨hxP, hxi_zero⟩

/-- For the `0,1` knapsack set
`K = {x ∈ {0,1}^n | ∑ j, a j * x j ≤ b}` with `a j ≤ b` for every `j`, the coordinate
inequality `x_j ≥ 0` defines a facet of `conv(K)`. -/
theorem lower_facet
    (a : Fin n → ℕ) (b : ℕ)
    (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) :
    facet_defining_inequality
      (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
      (lowerCoeff j)
      0 := by
  let P := zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)
  have hvalid :
      is_valid_inequality P (lowerCoeff j) 0 := by
    apply is_valid_inequality_iff.mpr
    intro x hxP
    -- Coordinate lower bounds come from the unit-box containment of the knapsack polytope.
    have hxj_nonneg := (coord_bounds hxP j).1
    simpa using neg_nonpos.mpr hxj_nonneg
  have hproper : is_proper_face P (zeroFace a b j) := by
    rw [is_proper_face_iff]
    refine ⟨?_, ?_, ?_⟩
    · -- The equality set of a valid inequality is an exposed face.
      simpa [P, zeroFace] using
        isExposed_face_set_of_valid_inequality hvalid
    · have hzeroP : (0 : Fin n → ℝ) ∈ P := by
        simpa [P] using zero_mem_zero_one_knapsack_polytope
          (fun i ↦ (a i : ℝ)) (show (0 : ℝ) ≤ b by exact_mod_cast Nat.zero_le b)
      -- The origin lies on the lower-bound face.
      exact ⟨0, (mem_zeroFace_iff).2 ⟨hzeroP, by simp⟩⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact (mem_zeroFace_iff.mp hx).1
      · intro hsubsetP
        have hsinglejP : Pi.single j (1 : ℝ) ∈ P := by
          exact single_one_mem_zero_one_knapsack_polytope
            (fun i ↦ (a i : ℝ)) j
            (not_mem_overweight_of_all_le a b ha_le_b j)
        have hsinglejFace :
            Pi.single j (1 : ℝ) ∈ zeroFace a b j :=
          hsubsetP hsinglejP
        have hsinglejEq := (mem_zeroFace_iff.mp hsinglejFace).2
        simp at hsinglejEq
  rw [facet_defining_inequality_iff, is_facet_iff]
  refine ⟨hvalid, hproper, ?_⟩
  intro G hG hsubset
  -- Maximality is proved by recovering the exposing functional of any
  -- containing proper face and showing it must be a scalar multiple of `-e_j`.
  exact eq_zeroFace_of_subset_proper_face a b ha_le_b j hG hsubset

/-- If every item fits individually in the `0,1` knapsack, the coordinate
inequality `x_j ≤ 1` defines a facet of `conv(K)` exactly when every pair
consisting of item `j` and one other item is jointly feasible, i.e. when
`a i + a j ≤ b` for all `i ≠ j`. -/
theorem upper_facet_iff
    (a : Fin n → ℕ) (b : ℕ)
    (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) :
    facet_defining_inequality
      (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
      (upperCoeff j)
      1 ↔
      ∀ i : Fin n, i ≠ j → a i + a j ≤ b := by
  let P := zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ)
  constructor
  · intro hfacet i hij
    by_contra hpair
    have hfacetFace : is_facet P (oneFace a b j) := by
      simpa [P, oneFace] using
        facet_defining_inequality_is_facet hfacet
    have hzeroProper : is_proper_face P (zeroFace a b i) := by
      -- The lower coordinate inequality defines a facet, hence a proper face.
      exact is_facet_to_is_proper_face <| by
        simpa [P, zeroFace] using
          facet_defining_inequality_is_facet
            (lower_facet a b ha_le_b i)
    have hsubset :
        oneFace a b j ⊆
          zeroFace a b i := by
      exact oneFace_subset_zeroFace_of_pair_infeasible
        a b hij hpair
    have hEq :
        zeroFace a b i =
          oneFace a b j :=
      is_facet_maximal hfacetFace hzeroProper hsubset
    have hzeroP : (0 : Fin n → ℝ) ∈ P := by
      simpa [P] using zero_mem_zero_one_knapsack_polytope
        (fun k ↦ (a k : ℝ)) (show (0 : ℝ) ≤ b by exact_mod_cast Nat.zero_le b)
    have hzeroInZeroFace :
        (0 : Fin n → ℝ) ∈ zeroFace a b i := by
      exact (mem_zeroFace_iff).2 ⟨hzeroP, by simp⟩
    have hzeroInOneFace :
        (0 : Fin n → ℝ) ∈ oneFace a b j := by
      exact hEq ▸ hzeroInZeroFace
    have hzeroNotOneFace :
        (0 : Fin n → ℝ) ∉ oneFace a b j := by
      intro hx
      have hEqOne := (mem_oneFace_iff.mp hx).2
      simp at hEqOne
    exact hzeroNotOneFace hzeroInOneFace
  · intro hpairwise
    have hvalid :
        is_valid_inequality P (upperCoeff j) 1 := by
      apply is_valid_inequality_iff.mpr
      intro x hxP
      -- Coordinate upper bounds also come from the unit-box containment.
      simpa using (coord_bounds hxP j).2
    have hproper : is_proper_face P (oneFace a b j) := by
      rw [is_proper_face_iff]
      refine ⟨?_, ?_, ?_⟩
      · -- The equality set of the valid upper-bound inequality is exposed.
        simpa [P, oneFace] using
          isExposed_face_set_of_valid_inequality hvalid
      · have hsinglejP :
            Pi.single j (1 : ℝ) ∈ P := by
          exact single_one_mem_zero_one_knapsack_polytope
            (fun i ↦ (a i : ℝ)) j
            (not_mem_overweight_of_all_le a b ha_le_b j)
        -- The `j`th singleton lies on the upper-bound face.
        exact ⟨Pi.single j 1,
          (mem_oneFace_iff).2 ⟨hsinglejP, by simp⟩⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          exact (mem_oneFace_iff.mp hx).1
        · intro hsubsetP
          have hzeroP : (0 : Fin n → ℝ) ∈ P := by
            simpa [P] using zero_mem_zero_one_knapsack_polytope
              (fun i ↦ (a i : ℝ)) (show (0 : ℝ) ≤ b by exact_mod_cast Nat.zero_le b)
          have hzeroFace : (0 : Fin n → ℝ) ∈ oneFace a b j :=
            hsubsetP hzeroP
          have hzeroEq := (mem_oneFace_iff.mp hzeroFace).2
          simp at hzeroEq
    rw [facet_defining_inequality_iff, is_facet_iff]
    refine ⟨hvalid, hproper, ?_⟩
    intro G hG hsubset
    -- Once pairwise-feasible two-singleton witnesses are in the face, any
    -- containing proper face must be exposed by a scalar multiple of `e_j`.
    exact eq_oneFace_of_subset_proper_face
      a b ha_le_b j hpairwise hG hsubset

/-- If every item fits individually in the `0,1` knapsack, the coordinate lower bound
`x_j ≥ 0` is facet-defining, and the coordinate upper bound `x_j ≤ 1` is facet-defining exactly
when every pair `{i, j}` is jointly feasible. -/
theorem coordinate_facets
    (a : Fin n → ℕ) (b : ℕ)
    (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) :
    facet_defining_inequality
        (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
        (lowerCoeff j)
        0 ∧
      (facet_defining_inequality
          (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
          (upperCoeff j)
          1 ↔
        ∀ i : Fin n, i ≠ j → a i + a j ≤ b) := by
  constructor
  · exact lower_facet a b ha_le_b j
  · exact upper_facet_iff a b ha_le_b j

/-- The coordinate upper bound is facet-defining when every item fits individually
and every distinct item fits jointly with item `j`. -/
theorem upper_facet_of_pairwise
    (a : Fin n → ℕ) (b : ℕ)
    (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n)
    (hpairwise : ∀ i : Fin n, i ≠ j → a i + a j ≤ b) :
    facet_defining_inequality
      (zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
      (upperCoeff j)
      1 :=
  (upper_facet_iff a b ha_le_b j).2 hpairwise

end ZeroOneKnapsack
