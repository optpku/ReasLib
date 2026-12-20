/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Cardinality
public import ReasLib.Optimization.IntegerProgramming.Representability
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-!
# Mixed-integer representability of support restrictions

In a nonnegative rational polytope, points with at most `k` positive coordinates
form a finite union of rational polytopes indexed by allowed supports. This
gives a mixed-integer linear representation. A lower bound on the number of
positive coordinates can instead give the half-open interval `(0, 1]`, which
fails the closedness property of bounded mixed-integer linear representable sets.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.12.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- On `Fin 1`, membership in `(0,1]` is exactly positivity of the
unique coordinate together with the upper bound `≤ 1`. -/
private lemma fin1_Ioc_positive_coordinate_iff
    (x : Fin 1 → ℝ) :
    x ∈ Set.Ioc (0 : Fin 1 → ℝ) 1 ↔ 0 < x 0 ∧ x 0 ≤ 1 := by
  rw [Set.mem_Ioc]
  constructor
  · intro hx
    rcases (Pi.lt_def.1 hx.1) with ⟨hx_nonneg, i, hi_pos⟩
    fin_cases i
    exact ⟨hi_pos, hx.2 0⟩
  · rintro ⟨hx_pos, hx_le_one⟩
    refine ⟨?_, ?_⟩
    · refine Pi.lt_def.2 ⟨?_, 0, hx_pos⟩
      intro i
      fin_cases i
      exact hx_pos.le
    · intro i
      fin_cases i
      exact hx_le_one

/-- On the one-dimensional unit interval, requiring at least one
positive coordinate gives the half-open interval `(0,1]`. -/
private lemma unitInterval_restrict_positive_eq_Ioc :
    pointsWithAtLeastPositive (Set.Icc (0 : Fin 1 → ℝ) 1) 1 =
      Set.Ioc (0 : Fin 1 → ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨hxIcc, hx_count⟩
    have hx_nonneg : 0 ≤ x 0 := by
      exact hxIcc.1 0
    have hx_le_one : x 0 ≤ 1 := by
      exact hxIcc.2 0
    have hx_pos : 0 < x 0 := by
      by_contra hx_not_pos
      have hx_eq_zero : x 0 = 0 := by
        exact le_antisymm (le_of_not_gt hx_not_pos) hx_nonneg
      have hcount_zero : positiveEntryCount x = 0 := by
        unfold positiveEntryCount
        simp [hx_eq_zero]
      omega
    exact (fin1_Ioc_positive_coordinate_iff x).2 ⟨hx_pos, hx_le_one⟩
  · intro hxIoc
    rcases (fin1_Ioc_positive_coordinate_iff x).1 hxIoc with ⟨hx_pos, hx_le_one⟩
    have hxIcc : x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
      rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
      constructor
      · intro i
        fin_cases i
        exact hx_pos.le
      · intro i
        fin_cases i
        exact hx_le_one
    have hcount_one : positiveEntryCount x = 1 := by
      have hfilter :
          Finset.univ.filter (fun i : Fin 1 ↦ 0 < x i) = {0} := by
        ext i
        fin_cases i
        simp [hx_pos]
      unfold positiveEntryCount
      rw [hfilter]
      simp
    refine ⟨hxIcc, ?_⟩
    omega

/-- If every listed vertex vanishes outside `T`, then every point of
their convex hull vanishes outside `T` as well. -/
private lemma support_restricted_convex_hull_zero_outside
    {n : ℕ}
    {ι : Type*}
    [Fintype ι]
    (T : Finset (Fin n))
    (vertex : ι → Fin n → ℚ)
    (hvertex : ∀ j i, i ∉ T → vertex j i = 0)
    {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (Set.range fun j : ι ↦ fun i : Fin n ↦ (vertex j i : ℝ))) :
    ∀ i, i ∉ T → x i = 0 := by
  let Z : Set (Fin n → ℝ) := {y | ∀ i, i ∉ T → y i = 0}
  have hvertex_subset : Set.range (fun j : ι ↦ fun i : Fin n ↦ (vertex j i : ℝ)) ⊆ Z := by
    rintro _ ⟨j, rfl⟩ i hi
    simpa [Z] using congrArg (fun q : ℚ ↦ (q : ℝ)) (hvertex j i hi)
  have hZ_convex : Convex ℝ Z := by
    intro y hy z hz a b ha hb hab i hi
    simp [Z, hy i hi, hz i hi]
  -- The coordinate-vanishing set is convex, so the convex hull stays inside it.
  exact (convexHull_min hvertex_subset hZ_convex hx)

/-- The one-dimensional half-open unit interval is bounded. -/
private lemma fin1_Ioc_unit_interval_isBounded :
    Bornology.IsBounded (Set.Ioc (0 : Fin 1 → ℝ) 1) := by
  refine
    (show Bornology.IsBounded (Metric.ball (0 : Fin 1 → ℝ) 2) from Metric.isBounded_ball).subset
      ?_
  intro x hx
  rcases (fin1_Ioc_positive_coordinate_iff x).1 hx with ⟨hx_pos, hx_le_one⟩
  -- On `Fin 1`, the sup norm is the absolute value of the unique coordinate.
  rw [Metric.mem_ball, dist_eq_norm]
  have hnorm_le_one : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
    intro i
    fin_cases i
    simpa [Real.norm_eq_abs, abs_of_nonneg hx_pos.le] using hx_le_one
  have hnorm_lt_two : ‖x‖ < (2 : ℝ) := by
    exact lt_of_le_of_lt hnorm_le_one (by norm_num)
  simpa using hnorm_lt_two

/-- The origin is a limit point of the half-open unit interval
`(0, 1] ⊆ ℝ`. -/
private lemma zero_mem_closure_fin1_Ioc_unit_interval :
    (0 : Fin 1 → ℝ) ∈ closure (Set.Ioc (0 : Fin 1 → ℝ) 1) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let y : Fin 1 → ℝ := fun _ ↦ min (ε / 2) (1 / 2)
  refine ⟨y, ?_, ?_⟩
  · -- The truncated midpoint stays inside `(0, 1]`.
    refine (fin1_Ioc_positive_coordinate_iff y).2 ?_
    constructor
    · have hy_pos : 0 < min (ε / 2) (1 / 2) := by
        refine lt_min ?_ (by norm_num)
        linarith
      simpa [y] using hy_pos
    · have hy_le_half : min (ε / 2) (1 / 2) ≤ (1 / 2 : ℝ) := by
        exact min_le_right _ _
      have hy_le_one : min (ε / 2) (1 / 2) ≤ (1 : ℝ) := by
        linarith
      simpa [y] using hy_le_one
  · -- Its norm is at most `ε / 2`, hence strictly less than `ε`.
    have hy_nonneg : 0 ≤ y 0 := by
      dsimp [y]
      exact le_min (by linarith) (by norm_num)
    have hy_lt_eps : y 0 < ε := by
      have hy_le_half : y 0 ≤ ε / 2 := by
        dsimp [y]
        exact min_le_left _ _
      linarith
    have hy_norm_lt_eps : ‖y‖ < ε := by
      apply (pi_norm_lt_iff hε).2
      intro i
      fin_cases i
      simpa [Real.norm_eq_abs, abs_of_nonneg hy_nonneg] using hy_lt_eps
    simpa [dist_eq_norm] using hy_norm_lt_eps

/-- A vanishing nonnegative weighted coordinate sum forces every weight
on a strictly positive coordinate to be zero. -/
private lemma zero_coordinate_sum_forces_zero_weight_on_positive_vertex
    {p : ℕ}
    {coeff coord : Fin p → ℝ}
    (hcoeff_nonneg : ∀ j, 0 ≤ coeff j)
    (hcoord_nonneg : ∀ j, 0 ≤ coord j)
    (hsum_zero : ∑ j, coeff j * coord j = 0) :
    ∀ j, 0 < coord j → coeff j = 0 := by
  intro j hj_pos
  have hterm_zero :
      coeff j * coord j = 0 := by
    -- Every nonnegative summand in a zero total sum must itself vanish.
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _hi ↦ mul_nonneg (hcoeff_nonneg i) (hcoord_nonneg i))).1 hsum_zero j
        (Finset.mem_univ j)
  exact (mul_eq_zero.mp hterm_zero).resolve_right (ne_of_gt hj_pos)

/-- If the positive-weight vertices all vanish outside `T`, then the
same full barycentric witness already places `x` in the support-restricted hull indexed by `T`. -/
private lemma mem_support_restricted_hull_of_full_barycentric
    {n p : ℕ}
    {vertex : Fin p → Fin n → ℚ}
    {T : Finset (Fin n)}
    {x : Fin n → ℝ}
    {coeff : Fin p → ℝ}
    (hcoeff_nonneg : ∀ j, 0 ≤ coeff j)
    (hcoeff_sum : ∑ j, coeff j = 1)
    (hcoeff_eq : ∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) = x)
    (hactive : ∀ j, coeff j ≠ 0 → ∀ i, i ∉ T → vertex j i = 0) :
    x ∈ convexHull ℝ
      (Set.range fun a : {j : Fin p // ∀ i, i ∉ T → vertex j i = 0} ↦
        fun i : Fin n ↦ (vertex a.1 i : ℝ)) := by
  classical
  let pred : Fin p → Prop := fun j ↦ ∀ i, i ∉ T → vertex j i = 0
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ.subtype pred, fun a ↦ coeff a.1, ?_, ?_, ?_⟩
  · -- The restricted coefficient family inherits nonnegativity from the full witness.
    intro a ha
    exact hcoeff_nonneg a.1
  · -- Inactive vertices have zero weight, so the restricted weights still sum to `1`.
    have hsum_filter :
        (Finset.univ.filter pred).sum coeff = 1 := by
      rw [Finset.sum_filter_of_ne]
      · exact hcoeff_sum
      · intro j hj hne
        exact hactive j hne
    rw [Finset.sum_subtype_eq_sum_filter]
    exact hsum_filter
  · -- The filter and subtype affine combinations agree.
    calc
      (Finset.univ.subtype pred).affineCombination ℝ
          (fun a : {j : Fin p // pred j} ↦
            fun i : Fin n ↦ (vertex a.1 i : ℝ))
          (fun a ↦ coeff a.1) =
        (Finset.univ.filter pred).affineCombination ℝ
          (fun j : Fin p ↦ fun i : Fin n ↦ (vertex j i : ℝ))
          coeff := by
            simpa [pred] using
              (Finset.affineCombination_subtype_eq_filter
                (s := Finset.univ)
                (w := coeff)
                (p := fun j : Fin p ↦ fun i : Fin n ↦ (vertex j i : ℝ))
                (pred := pred))
      _ = Finset.univ.affineCombination ℝ
            (fun j : Fin p ↦ fun i : Fin n ↦ (vertex j i : ℝ))
            coeff := by
              rw [Finset.affineCombination_filter_of_ne]
              intro j hj hne
              exact hactive j hne
      _ = x := by
            rw [Finset.affineCombination_eq_linear_combination
              Finset.univ
              (fun j ↦ fun i : Fin n ↦ (vertex j i : ℝ))
              coeff
              hcoeff_sum]
            exact hcoeff_eq

/-- Once a rational vertex presentation of `P` is fixed, the points of
`P` with at most `k` positive coordinates are exactly the union of the support-restricted convex
hulls indexed by supports of size at most `k`. -/
lemma atMostKPositive_eq_iUnion_supportHulls
    {n p : ℕ}
    (P : Set (Fin n → ℝ))
    (k : ℕ)
    (vertex : Fin p → Fin n → ℚ)
    (hP_nonneg : P ⊆ Set.Ici (0 : Fin n → ℝ))
    (hvertex_nonneg : ∀ i j, 0 ≤ vertex j i)
    (hP_eq : P = convexHull ℝ (Set.range fun j : Fin p ↦ fun i : Fin n ↦ (vertex j i : ℝ)))
    (hbary : ∀ x, x ∈ P ↔
      ∃ coeff : Fin p → ℝ,
        (∀ j, 0 ≤ coeff j) ∧
          (∑ j, coeff j = 1) ∧
          (∑ j, coeff j • (fun i : Fin n ↦ (vertex j i : ℝ)) = x)) :
    pointsWithAtMostPositive P k =
      ⋃ T : {T : Finset (Fin n) // T.card ≤ k},
        convexHull ℝ
          (Set.range fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦
            fun i : Fin n ↦ (vertex a.1 i : ℝ)) := by
  classical
  let SupportFamily : Type := {T : Finset (Fin n) // T.card ≤ k}
  let Q : SupportFamily → Set (Fin n → ℝ) := fun T ↦
    convexHull ℝ
      (Set.range fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦
        fun i : Fin n ↦ (vertex a.1 i : ℝ))
  ext x
  constructor
  · rintro ⟨hxP, hx_count⟩
    let T0 : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < x i
    let T : SupportFamily := ⟨T0, by simpa [positiveEntryCount, T0] using hx_count⟩
    rcases (hbary x).1 hxP with ⟨coeff, hcoeff_nonneg, hcoeff_sum, hcoeff_eq⟩
    have hactive :
        ∀ j, coeff j ≠ 0 → ∀ i, i ∉ T0 → vertex j i = 0 := by
      intro j hcoeff_ne i hi_out
      have hxi_not_pos : ¬ 0 < x i := by
        simpa [T0] using hi_out
      have hxi_zero : x i = 0 := by
        exact le_antisymm (le_of_not_gt hxi_not_pos) ((hP_nonneg hxP) i)
      have hcoord_nonneg : ∀ l : Fin p, 0 ≤ (vertex l i : ℝ) := by
        intro l
        exact_mod_cast hvertex_nonneg i l
      have hsum_zero : ∑ l : Fin p, coeff l * (vertex l i : ℝ) = 0 := by
        have hcoord_eq := congrFun hcoeff_eq i
        simpa [Finset.sum_apply, Pi.smul_apply, hxi_zero, mul_comm, mul_left_comm, mul_assoc] using
          hcoord_eq
      have hnot_pos : ¬ 0 < (vertex j i : ℝ) := by
        intro hj_pos
        exact hcoeff_ne
          ((zero_coordinate_sum_forces_zero_weight_on_positive_vertex
            hcoeff_nonneg hcoord_nonneg hsum_zero) j hj_pos)
      have hcoord_zero_real : (vertex j i : ℝ) = 0 := by
        exact le_antisymm (le_of_not_gt hnot_pos) (hcoord_nonneg j)
      exact_mod_cast hcoord_zero_real
    have hxQ0 :
        x ∈ convexHull ℝ
          (Set.range fun a : {j : Fin p // ∀ i, i ∉ T0 → vertex j i = 0} ↦
            fun i : Fin n ↦ (vertex a.1 i : ℝ)) := by
      -- The barycentric witness already uses only vertices supported on `T0`.
      exact mem_support_restricted_hull_of_full_barycentric
        hcoeff_nonneg hcoeff_sum hcoeff_eq hactive
    have hxQ : x ∈ Q T := by
      simpa [Q, T, T0] using hxQ0
    exact Set.mem_iUnion.2 ⟨T, hxQ⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨T, hxT⟩
    have hxT' :
        x ∈ convexHull ℝ
          (Set.range fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦
            fun i : Fin n ↦ (vertex a.1 i : ℝ)) := by
      simpa [Q] using hxT
    have hxP : x ∈ P := by
      -- Every support-restricted vertex is one of the original vertices, so its hull stays in `P`.
      rw [hP_eq]
      refine (convexHull_mono ?_) hxT'
      rintro _ ⟨a, rfl⟩
      exact ⟨a.1, rfl⟩
    have hx_zero_outside : ∀ i, i ∉ T.1 → x i = 0 := by
      -- Coordinates outside `T.1` vanish on each active vertex and hence on the whole hull.
      exact support_restricted_convex_hull_zero_outside
        T.1
        (fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦ fun i : Fin n ↦ vertex a.1 i)
        (fun a i hi ↦ a.2 i hi)
        hxT'
    have hpositive_subset : Finset.univ.filter (fun i : Fin n ↦ 0 < x i) ⊆ T.1 := by
      intro i hi
      by_contra hi_out
      have hxi_zero := hx_zero_outside i hi_out
      have hxi_pos : 0 < x i := by
        exact (Finset.mem_filter.mp hi).2
      exact (ne_of_gt hxi_pos) hxi_zero
    have hcount_le : positiveEntryCount x ≤ T.1.card := by
      unfold positiveEntryCount
      exact Finset.card_le_card hpositive_subset
    exact ⟨hxP, le_trans hcount_le T.2⟩

/-- The subset of the one-dimensional unit interval with a positive coordinate is
not mixed-integer linear representable. -/
theorem interval_positive_subset_not_representable :
    ¬ is_mixed_integer_linear_representable
      (pointsWithAtLeastPositive (Set.Icc (0 : Fin 1 → ℝ) 1) 1) := by
  rw [unitInterval_restrict_positive_eq_Ioc]
  intro hrepr
  have hclosed :=
    isClosed_of_bounded_mixed_integer_linear_representable hrepr fin1_Ioc_unit_interval_isBounded
  have hzero : (0 : Fin 1 → ℝ) ∈ Set.Ioc (0 : Fin 1 → ℝ) 1 := by
    simpa only [hclosed.closure_eq] using zero_mem_closure_fin1_Ioc_unit_interval
  exact (lt_irrefl 0) ((fin1_Ioc_positive_coordinate_iff 0).1 hzero).1

/-- Some nonnegative polytope has a restriction to points with at least `k > 0` positive
coordinates that is not mixed-integer linear representable. -/
theorem exists_atLeastPositive_not_representable :
    ∃ n : ℕ, ∃ P : Set (Fin n → ℝ), ∃ k : ℕ,
      0 < k ∧
      P ⊆ Set.Ici (0 : Fin n → ℝ) ∧
      (∃ V : Finset (Fin n → ℝ), P = convexHull ℝ (V : Set (Fin n → ℝ))) ∧
      ¬ is_mixed_integer_linear_representable
        (pointsWithAtLeastPositive P k) := by
  refine ⟨1, Set.Icc (0 : Fin 1 → ℝ) 1, 1, ?_, ?_, ?_, ?_⟩
  · norm_num
  · intro x hx
    exact hx.1
  · refine ⟨{(0 : Fin 1 → ℝ), 1}, ?_⟩
    -- The unit interval is the segment between its two endpoints.
    have hpair :
        Set.Icc (0 : Fin 1 → ℝ) 1 =
          convexHull ℝ ({(0 : Fin 1 → ℝ), 1} : Set (Fin 1 → ℝ)) := by
      rw [convexHull_pair, segment_eq_image_lineMap]
      ext x
      constructor
      · intro hx
        refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, ?_⟩
        ext i
        fin_cases i
        simp [AffineMap.lineMap_apply]
      · rintro ⟨t, ht, rfl⟩
        rw [Set.mem_Icc, Pi.le_def, Pi.le_def]
        constructor
        · intro i
          fin_cases i
          simpa [AffineMap.lineMap_apply] using ht.1
        · intro i
          fin_cases i
          simpa [AffineMap.lineMap_apply] using ht.2
    simpa [Finset.coe_insert, Finset.coe_singleton] using hpair
  · simpa using interval_positive_subset_not_representable

/-- The points of a nonnegative rational polytope with at most `k` strictly positive
coordinates form a mixed-integer linear representable set. -/
theorem atMostKPositive_subset_is_representable
    {n : ℕ}
    (P : Set (Fin n → ℝ))
    (k : ℕ)
    (hP_nonneg : P ⊆ Set.Ici (0 : Fin n → ℝ))
    (hP_rational : P.IsRationalPolytope) :
    is_mixed_integer_linear_representable
      (pointsWithAtMostPositive P k) := by
  classical
  rcases hP_rational.exists_barycentric_data_with_bounds P hP_nonneg with
    ⟨p, vertex, M, hbounds, hP_eq, hbary⟩
  let SupportFamily : Type := {T : Finset (Fin n) // T.card ≤ k}
  let Q : SupportFamily → Set (Fin n → ℝ) := fun T ↦
    convexHull ℝ
      (Set.range fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦
        fun i : Fin n ↦ (vertex a.1 i : ℝ))
  have hdecomp : pointsWithAtMostPositive P k = ⋃ T : SupportFamily, Q T := by
    -- Decompose by the support of the positive coordinates.
    simpa [SupportFamily, Q] using
      atMostKPositive_eq_iUnion_supportHulls
        P
        k
        vertex
        hP_nonneg
        (fun i j ↦ (hbounds i j).1)
        hP_eq
        hbary
  have hQ_rational : ∀ T : SupportFamily, (Q T).IsRationalPolytope := by
    intro T
    -- Each support-restricted hull is still a convex hull of finitely many rational vertices.
    simpa [Q] using
      isRationalPolytope_convexHull_range_of_fintype
        (vertex := fun a : {j : Fin p // ∀ i, i ∉ T.1 → vertex j i = 0} ↦
          fun i : Fin n ↦ vertex a.1 i)
  rw [hdecomp]
  exact iUnion_rationalPolytopes_is_representable Q hQ_rational

end ReasLib.Optimization.IntegerProgramming

end
