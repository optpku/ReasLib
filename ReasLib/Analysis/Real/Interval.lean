/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Tactic.Linarith

/-!
# Real interval bounds and projections

The distance from a point in a closed interval to a fixed center is
bounded by the larger of the two endpoint distances. Inclusion of open
intervals bounds the distance between their centers by the difference
of their radii. A point sufficiently close to an interior point can be
joined to it by a closed segment contained in the open interval.

Clipping to a closed nonnegative interval or to the nonnegative ray
uniquely minimizes squared distance. The module relates a finite
extended-real upper bound to real interval membership and uses
adjacent intervals of a finite chain to propagate positivity.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 6.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 4, Section 4.3.
* Terence Tao, *Analysis II*, Chapter 4, Sections 4.1 and 4.2.
-/

@[expose] public section

/-- The distance from a point in an unordered real interval to any real center is bounded by the maximum endpoint distance. -/
lemma Real.abs_sub_le_max_abs_sub_of_mem_uIcc
    {a y z x : ℝ} (hx : x ∈ Set.uIcc y z) :
    |x - a| ≤ max |y - a| |z - a| := by
  rcases Set.mem_uIcc.mp hx with hxy | hxy
  · have hbase : |x - a| ≤ max (z - a) (a - y) :=
      abs_sub_le_max_sub hxy.1 hxy.2 a
    have hz : z - a ≤ |z - a| := le_abs_self (z - a)
    have hy : a - y ≤ |y - a| := by
      have hy' : -(y - a) ≤ |y - a| := neg_le_abs (y - a)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hy'
    have hmax : max (z - a) (a - y) ≤ max |y - a| |z - a| := by
      exact max_le_iff.mpr
        ⟨le_trans hz (le_max_right |y - a| |z - a|),
          le_trans hy (le_max_left |y - a| |z - a|)⟩
    exact le_trans hbase hmax
  · have hbase : |x - a| ≤ max (y - a) (a - z) :=
      abs_sub_le_max_sub hxy.1 hxy.2 a
    have hy : y - a ≤ |y - a| := le_abs_self (y - a)
    have hz : a - z ≤ |z - a| := by
      have hz' : -(z - a) ≤ |z - a| := neg_le_abs (z - a)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hz'
    have hmax : max (y - a) (a - z) ≤ max |y - a| |z - a| := by
      exact max_le_iff.mpr
        ⟨le_trans hy (le_max_left |y - a| |z - a|),
          le_trans hz (le_max_right |y - a| |z - a|)⟩
    exact le_trans hbase hmax

/-- Bounds on the endpoints of centered real intervals bound their center distance by the difference of their radii. -/
lemma Real.abs_sub_le_sub_of_endpoint_bounds
    (a0 b r s : ℝ)
    (hleft : a0 - r ≤ b - s) (hright : b + s ≤ a0 + r) :
    |a0 - b| ≤ r - s := by
  refine abs_le.mpr ?_
  constructor
  · linarith
  · linarith

/-- Inclusion of a positive centered open real interval bounds the center distance by the difference of radii, and strictly by the outer radius. -/
lemma Real.center_distance_le_sub_of_Ioo_subset
    (a b r s : ℝ) (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo (a - r) (a + r)) :
    |a - b| ≤ r - s ∧ |a - b| < r := by
  have hnonempty : b - s < b + s := by linarith
  have hendpoints := (Set.Ioo_subset_Ioo_iff hnonempty).1 hsub
  have hAbsLe := Real.abs_sub_le_sub_of_endpoint_bounds a b r s hendpoints.1 hendpoints.2
  have hrs : r - s < r := by linarith
  exact ⟨hAbsLe, lt_of_le_of_lt hAbsLe hrs⟩

/-- Projection onto the real interval `[0, b]` minimizes the squared distance to the base point. -/
theorem nonnegative_interval_projection_gap
    (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b) :
    ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2) ≤ (u - x) ^ 2 := by
  -- Split according to whether the projection lands on the left endpoint, in the interval, or on
  -- the right endpoint.
  by_cases hx0 : x ≤ 0
  · have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = 0 := by
      rw [Set.coe_projIcc]
      simp [hx0]
    rw [hc_eq]
    nlinarith [hu.1, hx0]
  · have hxpos : 0 < x := lt_of_not_ge hx0
    by_cases hxin : x ≤ b
    · have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = x := by
        rw [Set.coe_projIcc]
        simp [le_of_lt hxpos, hxin]
      rw [hc_eq]
      nlinarith [sq_nonneg (u - x)]
    · have hxb : b < x := lt_of_not_ge hxin
      have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = b := by
        rw [Set.coe_projIcc]
        simp [hb, le_of_lt hxb]
      rw [hc_eq]
      nlinarith [hu.2, hxb]

/-- A point of `[0, b]` with the same squared distance to the base point as its interval projection equals that projection. -/
theorem nonnegative_interval_projection_eq_of_sq_eq
    (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b)
    (heq :
      (u - x) ^ 2 = ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2)) :
    u = ((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) := by
  -- The same three projection regimes show that equality is possible only at the projected point.
  by_cases hx0 : x ≤ 0
  · have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = 0 := by
      rw [Set.coe_projIcc]
      simp [hx0]
    rw [hc_eq] at heq ⊢
    nlinarith [hu.1, hx0]
  · have hxpos : 0 < x := lt_of_not_ge hx0
    by_cases hxin : x ≤ b
    · have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = x := by
        rw [Set.coe_projIcc]
        simp [le_of_lt hxpos, hxin]
      rw [hc_eq] at heq ⊢
      nlinarith
    · have hxb : b < x := lt_of_not_ge hxin
      have hc_eq : (((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ)) = b := by
        rw [Set.coe_projIcc]
        simp [hb, le_of_lt hxb]
      rw [hc_eq] at heq ⊢
      nlinarith [hu.2, hxb]

/-- Projection onto the nonnegative real ray minimizes the squared distance to the base point. -/
theorem nonnegative_ray_projection_gap (x u : ℝ) (hu : 0 ≤ u) :
    ((max x 0 - x) ^ 2) ≤ (u - x) ^ 2 := by
  -- The projection is `0` to the left of the ray and `x` on the ray itself.
  by_cases hx0 : x ≤ 0
  · have hc_eq : max x 0 = 0 := by
      simp [hx0]
    rw [hc_eq]
    nlinarith [hu, hx0]
  · have hxpos : 0 < x := lt_of_not_ge hx0
    have hc_eq : max x 0 = x := by
      simp [le_of_lt hxpos]
    rw [hc_eq]
    nlinarith [sq_nonneg (u - x)]

/-- A nonnegative real point with the same squared distance to the base point as its ray projection equals that projection. -/
theorem nonnegative_ray_projection_eq_of_sq_eq
    (x u : ℝ) (hu : 0 ≤ u) (heq : (u - x) ^ 2 = (max x 0 - x) ^ 2) :
    u = max x 0 := by
  -- Equality is only possible at the endpoint `0` or at the interior point `x`.
  by_cases hx0 : x ≤ 0
  · have hc_eq : max x 0 = 0 := by
      simp [hx0]
    rw [hc_eq] at heq ⊢
    nlinarith [hu, hx0]
  · have hxpos : 0 < x := lt_of_not_ge hx0
    have hc_eq : max x 0 = x := by
      simp [le_of_lt hxpos]
    rw [hc_eq] at heq ⊢
    nlinarith

/-- Points sufficiently close to `x₀` stay inside `(a, b)`, and the whole interval between
them and `x₀` also lies in `(a, b)`. -/
lemma interval_subset_Ioo_of_abs_sub_lt {a b x0 x : ℝ}
    (hx0 : x0 ∈ Set.Ioo a b)
    (hx : |x - x0| < min (x0 - a) (b - x0)) :
    Set.Icc (min x x0) (max x x0) ⊆ Set.Ioo a b := by
  intro y hy
  have hx0_left : a < x0 := hx0.1
  have hx0_right : x0 < b := hx0.2
  have hx_lt_left : |x - x0| < x0 - a := lt_of_lt_of_le hx (min_le_left _ _)
  have hx_lt_right : |x - x0| < b - x0 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_gt : a < x := by
    have hx_lower : a - x0 < x - x0 := by
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (abs_lt.mp hx_lt_left).1
    have hx_lower' := add_lt_add_right hx_lower x0
    simpa using hx_lower'
  have hx_lt' : x < b := by
    have hx_upper : x - x0 < b - x0 := (abs_lt.mp hx_lt_right).2
    have hx_upper' := add_lt_add_right hx_upper x0
    simpa using hx_upper'
  have hmin : a < min x x0 := lt_min hx_gt hx0_left
  have hmax : max x x0 < b := max_lt_iff.mpr ⟨hx_lt', hx0_right⟩
  refine ⟨lt_of_lt_of_le hmin hy.1, lt_of_le_of_lt hy.2 hmax⟩

/-- For a finite extended nonnegative endpoint η, the conditions `0 ≤ y` and `(y : EReal) ≤ η` are equivalent to membership in the real interval `[0, η.toReal]`. -/
theorem nonnegative_interval_mem_iff_mem_Icc_toReal
    (eta : ENNReal) (hfin : eta ≠ ⊤) (y : ℝ) :
    (0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)) ↔ y ∈ Set.Icc 0 eta.toReal := by
  constructor
  · intro hy
    refine ⟨hy.1, ?_⟩
    rw [← EReal.coe_ennreal_toReal hfin] at hy
    exact EReal.coe_le_coe_iff.mp hy.2
  · intro hy
    refine ⟨hy.1, ?_⟩
    rw [← EReal.coe_ennreal_toReal hfin]
    exact EReal.coe_le_coe_iff.mpr hy.2

/-- The distance from a point between two real endpoints to one endpoint is bounded
by the distance between the endpoints. -/
lemma Real.abs_sub_le_of_mem_Icc_min_max {x x0 y : ℝ}
    (hy : y ∈ Set.Icc (min x x0) (max x x0)) : |y - x0| ≤ |x - x0| := by
  rw [Set.mem_Icc] at hy
  by_cases h : x ≤ x0
  · have hxy : x ≤ y := by simpa [min_eq_left h] using hy.1
    have hyx : y ≤ x0 := by simpa [max_eq_right h] using hy.2
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · have h' : x0 ≤ x := le_of_not_ge h
    have hxy : x0 ≤ y := by simpa [min_eq_right h'] using hy.1
    have hyx : y ≤ x := by simpa [max_eq_left h'] using hy.2
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr h')]
    linarith

/-- Adjacent closed intervals in a finite chain of real cuts cover the interval from
the first cut to the last. The intermediate cuts can occur in any order because the
first crossing of the point supplies a covering interval. -/
theorem Real.exists_mem_Icc_adjacent (n : ℕ) (cuts : Fin (n + 2) → ℝ) {x : ℝ}
    (hleft : cuts 0 ≤ x) (hright : x ≤ cuts (Fin.last (n + 1))) :
    ∃ i : Fin (n + 1), x ∈ Set.Icc (cuts i.castSucc) (cuts i.succ) := by
  induction n with
  | zero => exact ⟨0, hleft, hright⟩
  | succ n ih =>
    by_cases hfirst : x ≤ cuts 1
    · exact ⟨0, hleft, hfirst⟩
    · have htailLeft : (fun i : Fin (n + 2) ↦ cuts i.succ) 0 ≤ x :=
        le_of_not_ge hfirst
      have htailRight : x ≤ (fun i : Fin (n + 2) ↦ cuts i.succ) (Fin.last (n + 1)) := by
        simpa using hright
      obtain ⟨i, hi⟩ := ih (fun i : Fin (n + 2) ↦ cuts i.succ) htailLeft htailRight
      refine ⟨i.succ, ?_, ?_⟩
      · simpa only [Fin.succ_castSucc] using hi.1
      · exact hi.2

/-- If a real-valued function is strictly positive on each adjacent closed interval
of a finite chain of cuts, it is strictly positive throughout the interval from the
first cut to the last, including its endpoints. -/
theorem Real.pos_of_Icc_chain (n : ℕ) (cuts : Fin (n + 2) → ℝ)
    (f : ℝ → ℝ)
    (hleaf : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc (cuts i.castSucc) (cuts i.succ), 0 < f x)
    {x : ℝ} (hleft : cuts 0 ≤ x) (hright : x ≤ cuts (Fin.last (n + 1))) :
    0 < f x := by
  obtain ⟨i, hi⟩ := Real.exists_mem_Icc_adjacent n cuts hleft hright
  exact hleaf i x hi
