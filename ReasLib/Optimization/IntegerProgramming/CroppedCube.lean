/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
public import ReasLib.Optimization.IntegerProgramming.ZeroOnePoints
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cropped cube and its half-integral layers

The cropped cube intersects the unit cube with one inequality per binary
vertex, requiring the sum of coordinate distances from that vertex to be
at least one half. The resulting set is convex, contains every half-integral
cube point with at least one half-coordinate, and has no binary points.
The layer lemmas express a point with `j + 1` half-coordinates as the midpoint
of two points with `j` half-coordinates by rounding one coordinate.
-/

@[expose] public section

namespace ReasLib.Optimization.IntegerProgramming

/-- The region in the full real coordinate space defined by the inequalities
`1 / 2 ≤ ∑ j ∈ J, x j + ∑ j ∉ J, (1 - x j)` for every subset `J` of the coordinates. The
second sum runs over the complement of `J`. -/
def vertexCutRegion
    (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ J : Finset (Fin n),
      (1 / 2 : ℝ) ≤
        Finset.sum J (fun j ↦ x j) +
          Finset.sum (Finset.univ \ J) (fun j ↦ (1 - x j))}

/-- Membership in `vertexCutRegion n` means satisfying the subset inequality for every
`J : Finset (Fin n)`. -/
theorem mem_vertexCutRegion_iff
    (n : ℕ)
    (x : Fin n → ℝ) :
    x ∈ vertexCutRegion n ↔
      ∀ J : Finset (Fin n),
        (1 / 2 : ℝ) ≤
          Finset.sum J (fun j ↦ x j) +
            Finset.sum (Finset.univ \ J) (fun j ↦ (1 - x j)) :=
  Iff.rfl

/-- The point `(1 / 2, …, 1 / 2)` in `ℝ^n`. -/
noncomputable def cubeCenter
    (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / 2

/-- Every coordinate of `cubeCenter n` is `1 / 2`. -/
theorem cubeCenter_apply
    (n : ℕ)
    (i : Fin n) :
    cubeCenter n i = 1 / 2 :=
  rfl

/-- The vertex-cut region has no binary points. -/
lemma zeroOnePoints_vertexCutRegion_eq_empty
    (n : ℕ) :
    zero_one_points (Nat.le_refl n) (vertexCutRegion n) = ∅ := by
  -- A binary point violates the inequality indexed by precisely its zero coordinates.
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_zero_one_points_iff] at hx
  rcases hx with ⟨hxPolytope, hxBinaryRaw⟩
  have hxBinary : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    simpa using hxBinaryRaw
  let J : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 0)
  have hineq := (mem_vertexCutRegion_iff n x).1 hxPolytope J
  have hleft : Finset.sum J (fun j ↦ x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hright : Finset.sum (Finset.univ \ J) (fun j ↦ 1 - x j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjNot : j ∉ J := (Finset.mem_sdiff.mp hj).2
    rcases hxBinary j with hjZero | hjOne
    · exfalso
      apply hjNot
      simp [J, hjZero]
    · simp [hjOne]
  rw [hleft, hright] at hineq
  norm_num at hineq

/-- The cropped cube is defined by the unit box constraints and the vertex inequalities
`∑_{j ∈ J} x_j + ∑_{j ∉ J} (1 - x_j) ≥ 1 / 2` for every coordinate subset `J`. -/
def croppedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x ∈ vertexCutRegion n}

/-- A point belongs to the cropped cube exactly when it satisfies the unit box constraints
and all the vertex inequalities. -/
theorem mem_croppedCube_iff
    {n : ℕ}
    {x : Fin n → ℝ} :
    x ∈ croppedCube n ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ J : Finset (Fin n),
          J.sum (fun j ↦ x j) + (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - x j) ≥
            (1 / 2 : ℝ) :=
  Iff.rfl

/-- The binary points `P ∩ {0, 1}ⁿ` of the cropped cube `P`. -/
def croppedCubeBinaryPoints (n : ℕ) : Set (Fin n → ℝ) :=
  zero_one_points (Nat.le_refl n) (croppedCube n)

/-- A point belongs to the binary subset of the cropped cube exactly when it belongs to
the cropped cube and every coordinate is in `{0, 1}`. -/
theorem mem_croppedCubeBinaryPoints_iff
    {n : ℕ}
    {x : Fin n → ℝ} :
    x ∈ croppedCubeBinaryPoints n ↔
      x ∈ croppedCube n ∧ ∀ j : Fin n, x j = 0 ∨ x j = 1 := by
  simpa [croppedCubeBinaryPoints] using
    (mem_zero_one_points_iff (Nat.le_refl n) (croppedCube n) x)

/-- The cropped cube contains no binary points. -/
theorem croppedCubeBinaryPoints_eq_empty
    (n : ℕ) :
    croppedCubeBinaryPoints n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxP, hxBinary⟩ := mem_croppedCubeBinaryPoints_iff.mp hx
  have hxCut : x ∈ vertexCutRegion n := hxP.2
  have hxCutBinary : x ∈ zero_one_points (Nat.le_refl n) (vertexCutRegion n) := by
    rw [mem_zero_one_points_iff]
    simpa using And.intro hxCut hxBinary
  rw [zeroOnePoints_vertexCutRegion_eq_empty] at hxCutBinary
  exact hxCutBinary

/-- The points with exactly `j` coordinates equal to `1 / 2` and every remaining
coordinate in `{0, 1}`. -/
def halfIntegralLayer (n j : ℕ) : Set (Fin n → ℝ) :=
  {x |
    (Finset.univ.filter (fun i : Fin n ↦ x i = (1 / 2 : ℝ))).card = j ∧
      ∀ i, x i = (1 / 2 : ℝ) ∨ x i = 0 ∨ x i = 1}

/-- Membership in `halfIntegralLayer n j` means that exactly `j` coordinates are
equal to `1 / 2` and every coordinate belongs to `{0, 1 / 2, 1}`. -/
theorem mem_halfIntegralLayer_iff
    {n j : ℕ}
    {x : Fin n → ℝ} :
    x ∈ halfIntegralLayer n j ↔
      (Finset.univ.filter (fun i : Fin n ↦ x i = (1 / 2 : ℝ))).card = j ∧
        ∀ i, x i = (1 / 2 : ℝ) ∨ x i = 0 ∨ x i = 1 :=
  Iff.rfl

/-- The all-half vector belongs to `F_n`. -/
theorem cubeCenter_mem_halfIntegralLayer
    (n : ℕ) :
    cubeCenter n ∈ halfIntegralLayer n n := by
  simp [halfIntegralLayer, cubeCenter_apply]

/-- The cropped cube is convex because its box and vertex inequalities are affine. -/
theorem convex_croppedCube
    (n : ℕ) :
    Convex ℝ (croppedCube n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_croppedCube_iff] at hx hy ⊢
  refine ⟨?_, ?_⟩
  · -- The box constraints are coordinatewise stable under convex combinations.
    intro i
    have hx0 := (hx.1 i).1
    have hx1 := (hx.1 i).2
    have hy0 := (hy.1 i).1
    have hy1 := (hy.1 i).2
    constructor
    · simpa [Pi.smul_apply] using
        add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    · change a * x i + b * y i ≤ 1
      nlinarith
  · -- Each parity inequality is affine in `x`, so the lower bound is preserved as well.
    intro J
    have hxJ := hx.2 J
    have hyJ := hy.2 J
    have hsumJ :
        J.sum (fun j ↦ (a • x + b • y) j) =
          a * J.sum (fun j ↦ x j) + b * J.sum (fun j ↦ y j) := by
      simp [Pi.smul_apply, Finset.mul_sum, Finset.sum_add_distrib]
    have hcoord :
        ∀ j : Fin n,
          (1 : ℝ) - (a • x + b • y) j =
            a * ((1 : ℝ) - x j) + b * ((1 : ℝ) - y j) := by
      intro j
      simp [Pi.smul_apply]
      nlinarith
    have hsumCompl :
        (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - (a • x + b • y) j) =
          a * (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - x j) +
            b * (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - y j) := by
      simp_rw [hcoord]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hsumJ, hsumCompl]
    nlinarith

/-- A point with coordinates in `{0, 1 / 2, 1}` and at least one half-coordinate satisfies
the box constraints and all the vertex inequalities of the cropped cube. -/
lemma mem_croppedCube_of_exists_half
    {n : ℕ}
    {x : Fin n → ℝ}
    (hvals : ∀ i, x i = (1 / 2 : ℝ) ∨ x i = 0 ∨ x i = 1)
    (hex : ∃ i, x i = (1 / 2 : ℝ)) :
    x ∈ croppedCube n := by
  rw [mem_croppedCube_iff]
  refine ⟨?_, ?_⟩
  · -- The three allowed coordinate values all lie in `[0, 1]`.
    intro i
    rcases hvals i with hhalf | hzero | hone
    · constructor <;> linarith
    · constructor <;> linarith
    · constructor <;> linarith
  · -- A half-coordinate contributes `1 / 2` to one side of every parity inequality.
    intro J
    rcases hex with ⟨i, hi⟩
    have hbox : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
      intro j
      rcases hvals j with hhalf | hzero | hone
      · constructor <;> linarith
      · constructor <;> linarith
      · constructor <;> linarith
    have hJnonneg : 0 ≤ J.sum (fun j ↦ x j) := by
      exact Finset.sum_nonneg fun j _ ↦ (hbox j).1
    have hComplNonneg : 0 ≤ (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - x j) := by
      exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hbox j).2
    by_cases hiJ : i ∈ J
    · -- If the half-coordinate lies in `J`, it contributes directly to the first sum.
      have hJtailNonneg : 0 ≤ (J.erase i).sum (fun j ↦ x j) := by
        exact Finset.sum_nonneg fun j _ ↦ (hbox j).1
      have hJhalf : (1 / 2 : ℝ) ≤ J.sum (fun j ↦ x j) := by
        have haux : (1 / 2 : ℝ) ≤ (J.erase i).sum (fun j ↦ x j) + x i := by
          nlinarith [hJtailNonneg, hi]
        calc
          (1 / 2 : ℝ) ≤ (J.erase i).sum (fun j ↦ x j) + x i := haux
          _ = J.sum (fun j ↦ x j) := by
                simpa [hi] using (Finset.sum_erase_add J (fun j : Fin n ↦ x j) hiJ)
      linarith
    · -- Otherwise the same half-coordinate appears in the complementary sum as `1 - 1 / 2`.
      have hiCompl : i ∈ Finset.univ \ J := by
        simp [hiJ]
      have hComplTailNonneg : 0 ≤ ((Finset.univ \ J).erase i).sum (fun j ↦ (1 : ℝ) - x j) := by
        exact Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hbox j).2
      have hComplHalf : (1 / 2 : ℝ) ≤ (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - x j) := by
        have haux :
            (1 / 2 : ℝ) ≤
              ((Finset.univ \ J).erase i).sum (fun j ↦ (1 : ℝ) - x j) + ((1 : ℝ) - x i) := by
          nlinarith [hComplTailNonneg, hi]
        calc
          (1 / 2 : ℝ) ≤ ((Finset.univ \ J).erase i).sum (fun j ↦ (1 : ℝ) - x j) + ((1 : ℝ) - x i) :=
              haux
          _ = (Finset.univ \ J).sum (fun j ↦ (1 : ℝ) - x j) := by
                simpa [hi] using
                  (Finset.sum_erase_add (Finset.univ \ J) (fun j : Fin n ↦ (1 : ℝ) - x j) hiCompl)
      linarith

/-- replacing one half-coordinate by `0` lowers the fractional-layer
count by exactly one. -/
private lemma halfIntegralLayer_update_zero_mem
    {n j : ℕ}
    {x : Fin n → ℝ}
    {i : Fin n}
    (hx : x ∈ halfIntegralLayer n (j + 1))
    (hi : x i = (1 / 2 : ℝ)) :
    Function.update x i 0 ∈ halfIntegralLayer n j := by
  rw [mem_halfIntegralLayer_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · -- The new half-coordinate set is the old one with `i` erased.
    have hfilter :
        Finset.univ.filter
            (fun k : Fin n ↦ Function.update x i 0 k = (1 / 2 : ℝ)) =
          (Finset.univ.filter (fun k : Fin n ↦ x k = (1 / 2 : ℝ))).erase i := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp [Function.update, hi]
      · simp [hk]
    rw [hfilter, Finset.card_erase_of_mem]
    · rw [hx.1]
      simp
    · simp [hi]
  · -- Away from `i`, the allowed values are unchanged; at `i` the value is now `0`.
    intro k
    by_cases hk : k = i
    · subst hk
      simp [Function.update]
    · simpa [hk] using hx.2 k

/-- replacing one half-coordinate by `1` lowers the fractional-layer
count by exactly one. -/
private lemma halfIntegralLayer_update_one_mem
    {n j : ℕ}
    {x : Fin n → ℝ}
    {i : Fin n}
    (hx : x ∈ halfIntegralLayer n (j + 1))
    (hi : x i = (1 / 2 : ℝ)) :
    Function.update x i 1 ∈ halfIntegralLayer n j := by
  rw [mem_halfIntegralLayer_iff] at hx ⊢
  refine ⟨?_, ?_⟩
  · -- Changing a half-coordinate to `1` removes exactly that half-coordinate from the filter.
    have hfilter :
        Finset.univ.filter
            (fun k : Fin n ↦ Function.update x i 1 k = (1 / 2 : ℝ)) =
          (Finset.univ.filter (fun k : Fin n ↦ x k = (1 / 2 : ℝ))).erase i := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp [Function.update, hi]
      · simp [hk]
    rw [hfilter, Finset.card_erase_of_mem]
    · rw [hx.1]
      simp
    · simp [hi]
  · -- The updated point stays `{0, 1 / 2, 1}`-valued coordinatewise.
    intro k
    by_cases hk : k = i
    · subst hk
      simp [Function.update]
    · simpa [hk] using hx.2 k

/-- A point with a half-coordinate is the midpoint of its two updates that round that
coordinate to zero and one. -/
private lemma midpoint_rounding_updates
    {n : ℕ}
    {x : Fin n → ℝ}
    {i : Fin n}
    (hi : x i = (1 / 2 : ℝ)) :
    midpoint ℝ (Function.update x i 0) (Function.update x i 1) = x := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [midpoint_eq_smul_add, hi]
  · simp [hk]

/-- Rounding a half-coordinate in layer `j + 1` to zero and one gives two points in layer `j`
whose midpoint is the original point. -/
theorem halfIntegralLayer_rounding
    {n j : ℕ}
    {x : Fin n → ℝ}
    {i : Fin n}
    (hx : x ∈ halfIntegralLayer n (j + 1))
    (hi : x i = (1 / 2 : ℝ)) :
    Function.update x i 0 ∈ halfIntegralLayer n j ∧
      Function.update x i 1 ∈ halfIntegralLayer n j ∧
      midpoint ℝ (Function.update x i 0) (Function.update x i 1) = x :=
  ⟨halfIntegralLayer_update_zero_mem hx hi, halfIntegralLayer_update_one_mem hx hi,
    midpoint_rounding_updates hi⟩

/-- A convex set containing layer `j` also contains layer `j + 1` by rounding a
half-coordinate and taking the midpoint. -/
lemma halfIntegralLayer_succ_subset_of_convex
    {n j : ℕ}
    {Q : Set (Fin n → ℝ)}
    (hQ : Convex ℝ Q)
    (hprev : halfIntegralLayer n j ⊆ Q) :
    halfIntegralLayer n (j + 1) ⊆ Q := by
  intro x hx
  have hcount := (mem_halfIntegralLayer_iff.mp hx).1
  have hpos : 0 < (Finset.univ.filter (fun i : Fin n ↦ x i = (1 / 2 : ℝ))).card := by
    rw [hcount]
    exact Nat.succ_pos j
  rcases Finset.card_pos.mp hpos with ⟨i, hiMem⟩
  have hi : x i = (1 / 2 : ℝ) := (Finset.mem_filter.mp hiMem).2
  obtain ⟨hx0, hx1, hmid⟩ := halfIntegralLayer_rounding hx hi
  rw [← hmid]
  exact hQ.midpoint_mem (hprev hx0) (hprev hx1)

end ReasLib.Optimization.IntegerProgramming
