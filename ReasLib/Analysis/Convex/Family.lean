/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Intrinsic
public import ReasLib.Analysis.MetricSpace.Bounded
public import ReasLib.Analysis.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.IntrinsicInterior
import ReasLib.Analysis.Convex.Supremum

/-!
# Bounds for families of convex functions

A common absolute bound on a positive closed thickening gives uniform boundedness
and a common Lipschitz constant on the original set. In finite dimensions, a
family of real-valued convex functions on a relatively open convex domain has
both properties on every closed bounded subset of the domain if it is pointwise
bounded above on a subset whose closure has a convex hull containing the domain,
and bounded below at a single point. The module also gives the separate upper
and lower bounds on compact subsets of an open domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

public section

open Set

namespace ConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If all functions in a convex family are uniformly bounded by `M` in absolute value on a positive closed
thickening of `S` contained in `C`, the family is uniformly bounded and equi-Lipschitz on `S`. -/
theorem family_bounds_of_abs_le_cthickening
    {I : Type*} {C S : Set E}
    {f : I → E → Real} (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {δ M : Real} (hδ : 0 < δ) (hcthick : Metric.cthickening δ S ⊆ C)
    (hM : ∀ i x, x ∈ Metric.cthickening δ S → |f i x| ≤ M) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  classical
  -- Uniform boundedness on `S` is immediate from the absolute bound on the thickening.
  have hSsub_ct : S ⊆ Metric.cthickening δ S :=
    (subset_closure.trans (Metric.closure_subset_cthickening δ S))
  have hM' : ∀ i x, x ∈ S → |f i x| ≤ max M 0 := by
    intro i x hx
    have : |f i x| ≤ M := hM i x (hSsub_ct hx)
    exact le_trans this (le_max_left _ _)
  have hUbdd : Function.UniformlyBoundedOn f S := by
    refine ⟨-(max M 0), (max M 0), ?_⟩
    intro i x hx
    have habs : |f i x| ≤ max M 0 := hM' i x hx
    exact ⟨(neg_le.1 (le_trans (neg_le_abs (f i x)) habs)), le_trans (le_abs_self (f i x)) habs⟩
  -- Equi-Lipschitz on `S` with constant `4 * (max M 0) / δ`.
  refine ⟨hUbdd, ?_⟩
  refine ⟨(2 * (max M 0) / (δ / 2)).toNNReal, ?_⟩
  intro i
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  by_cases hxy : dist x y < δ / 2
  · -- Local Lipschitz near `x` from convexity + uniform bound on `ball x δ`.
    have hball_ct : Metric.ball x δ ⊆ Metric.cthickening δ S := by
      exact
        (Metric.ball_subset_thickening hx δ).trans (Metric.thickening_subset_cthickening δ S)
    have hball_C : Metric.ball x δ ⊆ C := hball_ct.trans hcthick
    have hconv_ball : ConvexOn ℝ (Metric.ball x δ) (f i) :=
      (hfconv i).subset hball_C (convex_ball x δ)
    have hε : 0 < δ / 2 := by linarith
    have hMball : ∀ a, dist a x < δ → |f i a| ≤ max M 0 := by
      intro a ha
      have ha' : a ∈ Metric.ball x δ := by simpa [Metric.mem_ball] using ha
      have habs : |f i a| ≤ M := hM i a (hball_ct ha')
      exact habs.trans (le_max_left _ _)
    have hlip_ball :
        LipschitzOnWith (2 * (max M 0) / (δ / 2)).toNNReal (f i) (Metric.ball x (δ - δ / 2)) :=
      (ConvexOn.lipschitzOnWith_of_abs_le (hf := hconv_ball) (hε := hε) (M := max M 0) hMball)
    have hxball : x ∈ Metric.ball x (δ / 2) := by
      -- `dist x x = 0 < δ/2`.
      simpa [Metric.mem_ball, dist_self] using (half_pos hδ)
    have hyball : y ∈ Metric.ball x (δ / 2) := by
      have : dist y x < δ / 2 := by simpa [dist_comm] using hxy
      simpa [Metric.mem_ball] using this
    have hradius : δ - δ / 2 = δ / 2 := by ring
    have hxball' : x ∈ Metric.ball x (δ - δ / 2) := by simpa [hradius] using hxball
    have hyball' : y ∈ Metric.ball x (δ - δ / 2) := by simpa [hradius] using hyball
    -- Apply the Lipschitz bound on the ball and rewrite the radius.
    simpa [hradius] using (hlip_ball.dist_le_mul x hxball' y hyball')
  · -- Far points: use uniform boundedness to control the difference.
    have hge : δ / 2 ≤ dist x y := le_of_not_gt hxy
    have hx_ct : x ∈ Metric.cthickening δ S := hSsub_ct hx
    have hy_ct : y ∈ Metric.cthickening δ S := hSsub_ct hy
    have hxabs : |f i x| ≤ max M 0 := (hM i x hx_ct).trans (le_max_left _ _)
    have hyabs : |f i y| ≤ max M 0 := (hM i y hy_ct).trans (le_max_left _ _)
    have hdist_le : dist (f i x) (f i y) ≤ 2 * (max M 0) := by
      -- `|a - b| ≤ |a| + |b| ≤ 2M`.
      have habs_sub : |f i x - f i y| ≤ |f i x| + |f i y| := by
        simpa using (abs_sub_le (f i x) 0 (f i y))
      have habs_sum : |f i x| + |f i y| ≤ (max M 0) + (max M 0) := by
        gcongr
      have : |f i x - f i y| ≤ (max M 0) + (max M 0) :=
        le_trans habs_sub (le_trans habs_sum (by rfl))
      -- turn `|f x - f y|` into `dist (f x) (f y)`
      simpa [Real.dist_eq, two_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    have hKnonneg : 0 ≤ 2 * (max M 0) / (δ / 2) := by
      have : 0 ≤ max M 0 := le_max_right _ _
      have : 0 ≤ 2 * (max M 0) := mul_nonneg (by norm_num) this
      exact div_nonneg this (by linarith)
    have hKcoe :
        ((2 * (max M 0) / (δ / 2)).toNNReal : ℝ) = 2 * (max M 0) / (δ / 2) :=
      Real.coe_toNNReal _ hKnonneg
    have hlarge :
        2 * (max M 0) ≤ (2 * (max M 0) / (δ / 2)) * dist x y := by
      calc
        2 * (max M 0) = (2 * (max M 0) / (δ / 2)) * (δ / 2) := by
          -- `a = (a / (δ/2)) * (δ/2)`
          field_simp [ne_of_gt hδ]
        _ ≤ (2 * (max M 0) / (δ / 2)) * dist x y := by
          gcongr
    exact le_trans hdist_le (by simpa [hKcoe, mul_assoc] using hlarge)

variable [FiniteDimensional ℝ E]

/-- Taking the closure of a convex set creates no new ambient interior points. -/
private theorem interior_closure_subset_of_convex (S : Set E) (hS : Convex ℝ S) :
    interior (closure S) ⊆ S := by
  intro x hx
  have hx' : x ∈ intrinsicInterior ℝ (closure S) := interior_subset_intrinsicInterior hx
  rw [hS.intrinsicInterior_closure] at hx'
  exact intrinsicInterior_subset hx'

/-- A convex family on an open convex domain `C` is uniformly bounded above on each
compact subset of `C` if it is pointwise bounded above on `C' ⊆ C` and `C` is contained
in the convex hull of the closure of `C'`. -/
theorem family_bddAboveOnCompact_of_bddOnSubset
    {I : Type*} {C : Set E}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (f : I → E → Real)
    (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C)
    (hC'hull : C ⊆ convexHull ℝ (closure C'))
    (hC'bdAbove : ∀ x ∈ C', BddAbove (Set.range fun i : I => f i x))
    {K : Set E} (hKcomp : IsCompact K) (hKsubset : K ⊆ C) :
    ∃ M : ℝ, ∀ i x, x ∈ K → f i x ≤ M := by
  obtain hI | hI := isEmpty_or_nonempty I
  · exact ⟨0, fun i ↦ hI.elim i⟩
  let D : Set E := {x ∈ C | BddAbove (range fun i : I ↦ f i x)}
  have hDconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hxC, Mx, hMx⟩
    rcases hy with ⟨hyC, My, hMy⟩
    refine ⟨hCconv hxC hyC ha hb hab, a * Mx + b * My, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi : f i (a • x + b • y) ≤ a * f i x + b * f i y := by
      simpa only [smul_eq_mul] using (hfconv i).2 hxC hyC ha hb hab
    exact hi.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hMx (mem_range_self i)) ha)
      (mul_le_mul_of_nonneg_left (hMy (mem_range_self i)) hb))
  have hC'D : C' ⊆ D := fun x hx ↦ ⟨hC'sub hx, hC'bdAbove x hx⟩
  have hCclD : C ⊆ closure D :=
    hC'hull.trans (convexHull_min (closure_mono hC'D) hDconv.closure)
  have hCD : C ⊆ D :=
    (hCopen.subset_interior_iff.mpr hCclD).trans (interior_closure_subset_of_convex D hDconv)
  have hbdd (x : E) (hx : x ∈ C) : BddAbove (range fun i : I ↦ f i x) := (hCD hx).2
  have hSup := @ConvexOn.sSup_range E I _ _ hI C (fun x i ↦ f i x) hfconv hbdd
  obtain ⟨M, hM⟩ := (hKcomp.image_of_continuousOn
    ((ConvexOn.continuousOn hCopen hSup).mono hKsubset)).bddAbove
  exact ⟨M, fun i x hx ↦ (le_csSup (hbdd x (hKsubset hx)) (mem_range_self i)).trans
    (hM (mem_image_of_mem _ hx))⟩

/-- If a convex family has a common upper bound on each compact subset of an open
domain `C` and a common lower bound at one point of `C`, it has a common lower bound
on each compact subset of `C`. -/
theorem family_bddBelowOnCompact_of_bddBelowAt
    {I : Type*} {C : Set E}
    (hCopen : IsOpen C) (f : I → E → Real)
    (hfconv : ∀ i, ConvexOn ℝ C (f i))
    (hexists_bddBelow : ∃ x₀ ∈ C, BddBelow (Set.range fun i : I => f i x₀))
    (hUpper :
      ∀ {K : Set E},
        IsCompact K → K ⊆ C → ∃ M : ℝ, ∀ i x, x ∈ K → f i x ≤ M)
    {K : Set E} (hKcomp : IsCompact K) (hKsubset : K ⊆ C) :
    ∃ m : ℝ, ∀ i x, x ∈ K → m ≤ f i x := by
  classical
  by_cases hKempty : K = ∅
  · subst hKempty
    refine ⟨0, ?_⟩
    intro i x hx
    simpa using hx.elim
  rcases hexists_bddBelow with ⟨x₀, hx₀C, hx₀bdd⟩
  rcases hx₀bdd with ⟨m₀, hm₀⟩
  -- Choose a small closed ball around `x₀` contained in `C`.
  rcases Metric.isOpen_iff.1 hCopen x₀ hx₀C with ⟨r, hrpos, hrsub⟩
  let r₀ : ℝ := r / 2
  have hr₀pos : 0 < r₀ := by simpa [r₀] using (half_pos hrpos)
  have hballsub : Metric.closedBall x₀ r₀ ⊆ C := by
    intro y hy
    apply hrsub
    have hylt : dist y x₀ < r := by
      have hy' : dist y x₀ ≤ r₀ := by simpa [Metric.mem_closedBall, dist_comm] using hy
      have : r₀ < r := by
        dsimp [r₀]
        linarith [hrpos]
      exact lt_of_le_of_lt hy' this
    simpa [Metric.mem_ball, dist_comm] using hylt
  have hballcomp : IsCompact (Metric.closedBall x₀ r₀) :=
    isCompact_closedBall x₀ r₀
  rcases hUpper (K := Metric.closedBall x₀ r₀) hballcomp hballsub with ⟨M₁, hM₁⟩
  -- Enclose `K` in a closed ball around `x₀`.
  have hKbdd : Bornology.IsBounded K := hKcomp.isBounded
  rcases hKbdd.subset_closedBall x₀ with ⟨R, hR⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hKempty
  have hRnonneg : 0 ≤ R := by
    rcases hKne with ⟨x, hxK⟩
    have hxR : x ∈ Metric.closedBall x₀ R := hR hxK
    have : dist x x₀ ≤ R := by simpa [Metric.mem_closedBall] using hxR
    exact le_trans dist_nonneg this
  let μ : ℝ := r₀ / (R + 1)
  have hμpos : 0 < μ := by
    have hden : 0 < R + 1 := by linarith [hRnonneg]
    exact div_pos hr₀pos hden
  refine ⟨((1 + μ) / μ) * m₀ - (1 / μ) * M₁, ?_⟩
  intro i x hxK
  -- Define the "reflected" point `y` near `x₀`.
  let y : E := x₀ + μ • (x₀ - x)
  have hyball : y ∈ Metric.closedBall x₀ r₀ := by
    have hxR : x ∈ Metric.closedBall x₀ R := hR hxK
    have hxle : dist x₀ x ≤ R := by
      have : dist x x₀ ≤ R := by simpa [Metric.mem_closedBall] using hxR
      simpa [dist_comm] using this
    have hy_le : dist y x₀ ≤ r₀ := by
      have hy0 : dist y x₀ = ‖y - x₀‖ := by simp [dist_eq_norm]
      have hy1 : y - x₀ = μ • (x₀ - x) := by
        -- `y = x₀ + μ • (x₀ - x)`
        simp [y]
      have hy2 : ‖y - x₀‖ = μ * ‖x₀ - x‖ := by
        calc
          ‖y - x₀‖ = ‖μ • (x₀ - x)‖ := by simp [hy1]
          _ = |μ| * ‖x₀ - x‖ := by simp [norm_smul]
          _ = μ * ‖x₀ - x‖ := by simp [abs_of_pos hμpos]
      have hxle' : ‖x₀ - x‖ ≤ R := by
        -- `‖x₀ - x‖ = dist x₀ x`
        simpa [dist_eq_norm] using hxle
      have hμnonneg : 0 ≤ μ := le_of_lt hμpos
      have hy3 : μ * ‖x₀ - x‖ ≤ μ * R := by gcongr
      have hRle : R ≤ R + 1 := by linarith
      have hμR : μ * R ≤ μ * (R + 1) := by
        exact mul_le_mul_of_nonneg_left hRle hμnonneg
      have hμmul : μ * (R + 1) = r₀ := by
        have hden : R + 1 ≠ 0 := by linarith [hRnonneg]
        dsimp [μ]
        field_simp [hden]
      have : μ * ‖x₀ - x‖ ≤ r₀ := by
        exact le_trans hy3 (by simpa [hμmul] using hμR)
      -- convert back to `dist`.
      simpa [hy0, hy2] using this
    simpa [Metric.mem_closedBall, dist_comm] using hy_le
  have hyC : y ∈ C := hballsub hyball
  have hxC : x ∈ C := hKsubset hxK
  have hm0i : m₀ ≤ f i x₀ := hm₀ ⟨i, rfl⟩
  have hM1i : f i y ≤ M₁ := hM₁ i y hyball
  -- Express `x₀` as a convex combination of `x` and `y`, then rearrange convexity.
  let a : ℝ := μ / (1 + μ)
  let b : ℝ := (1 : ℝ) / (1 + μ)
  have hden : (1 + μ) ≠ 0 := by linarith [hμpos]
  have ha0 : 0 ≤ a := by
    have hpos : 0 < 1 + μ := by linarith [hμpos]
    exact div_nonneg (le_of_lt hμpos) (le_of_lt hpos)
  have hb0 : 0 ≤ b := by
    have hpos : 0 < 1 + μ := by linarith [hμpos]
    exact div_nonneg (by norm_num) (le_of_lt hpos)
  have hab : a + b = (1 : ℝ) := by
    dsimp [a, b]
    field_simp [hden]
    ring
  have hx0comb : a • x + b • y = x₀ := by
    have hbμ : b * μ = a := by
      dsimp [a, b]
      ring
    calc
      a • x + b • y = a • x₀ + b • x₀ := by
        dsimp only [y]
        rw [smul_add, smul_smul, hbμ, smul_sub]
        abel
      _ = x₀ := by rw [← add_smul, hab, one_smul]
  have hconv :=
    (hfconv i).2 hxC hyC ha0 hb0 hab
  have hconv' : f i x₀ ≤ a * f i x + b * f i y := by
    -- Rewrite the `•`-form inequality as multiplication and use `hx0comb`.
    simpa [hx0comb, smul_eq_mul] using hconv
  -- Rearrange using the bounds at `x₀` and `y`.
  have hμne : μ ≠ 0 := ne_of_gt hμpos
  have : ((1 + μ) / μ) * m₀ - (1 / μ) * M₁ ≤ f i x := by
    have htpos : 0 < 1 + μ := by linarith [hμpos]
    -- From `hconv'`, clear denominators by multiplying by `1+μ`.
    have hconv'' : (1 + μ) * f i x₀ ≤ μ * f i x + f i y := by
      have hmul : (1 + μ) * f i x₀ ≤ (1 + μ) * (a * f i x + b * f i y) :=
        mul_le_mul_of_nonneg_left hconv' (by linarith [hμpos])
      have hcoef1 : (1 + μ) * a = μ := by
        dsimp [a]
        field_simp [hden]
      have hcoef2 : (1 + μ) * b = 1 := by
        dsimp [b]
        field_simp [hden]
      have hrhs : (1 + μ) * (a * f i x + b * f i y) = μ * f i x + f i y := by
        calc
          (1 + μ) * (a * f i x + b * f i y)
              = (1 + μ) * (a * f i x) + (1 + μ) * (b * f i y) := by ring
          _ = ((1 + μ) * a) * f i x + ((1 + μ) * b) * f i y := by ring
          _ = μ * f i x + (1 : ℝ) * f i y := by simp [hcoef1, hcoef2]
          _ = μ * f i x + f i y := by simp
      simpa [hrhs] using hmul
    -- Now use the pointwise bounds at `x₀` and `y` and rearrange.
    have hm0' : (1 + μ) * m₀ ≤ (1 + μ) * f i x₀ := by
      exact mul_le_mul_of_nonneg_left hm0i (by linarith [hμpos])
    have hupper' : f i y ≤ M₁ := hM1i
    have hμfx : (1 + μ) * m₀ - M₁ ≤ μ * f i x := by
      linarith [hconv'', hm0', hupper']
    have hdiv : ((1 + μ) * m₀ - M₁) / μ ≤ f i x := by
      have : (1 + μ) * m₀ - M₁ ≤ f i x * μ := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hμfx
      exact (div_le_iff₀ hμpos).2 this
    have hre : ((1 + μ) * m₀ - M₁) / μ = ((1 + μ) / μ) * m₀ - (1 / μ) * M₁ := by
      field_simp [hμne]
    simpa [hre] using hdiv
  exact this

/-- On an open convex domain `C`, a convex family has common two-sided bounds on compact
subsets of `C` if it is pointwise bounded above on `C' ⊆ C`, the convex hull of the
closure of `C'` contains `C`, and the family has a common lower bound at one point of `C`. -/
theorem family_uniformlyBoundedOnCompact_of_bddOnSubset
    {I : Type*} {C : Set E}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (f : I → E → Real)
    (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C)
    (hC'hull : C ⊆ convexHull ℝ (closure C'))
    (hC'bdAbove : ∀ x ∈ C', BddAbove (Set.range fun i : I => f i x))
    (hexists_bddBelow : ∃ x ∈ C, BddBelow (Set.range fun i : I => f i x))
    {K : Set E} (hKcomp : IsCompact K) (hKsubset : K ⊆ C) :
    Function.UniformlyBoundedOn f K := by
  -- Bound the family above on `K` using the hull containment.
  rcases
      family_bddAboveOnCompact_of_bddOnSubset
        hCopen hCconv f hfconv hC'sub hC'hull hC'bdAbove (K := K) hKcomp hKsubset with
    ⟨M, hM⟩
  -- Combine compact upper bounds with a lower bound at one point.
  rcases
      family_bddBelowOnCompact_of_bddBelowAt
        hCopen f hfconv hexists_bddBelow
        (hUpper := fun {K} hKc hKsub =>
      family_bddAboveOnCompact_of_bddOnSubset
        hCopen hCconv f hfconv hC'sub hC'hull hC'bdAbove (K := K) hKc hKsub)
        (K := K) hKcomp hKsubset with
    ⟨m, hm⟩
  refine ⟨m, M, ?_⟩
  intro i x hxK
  exact ⟨hm i x hxK, hM i x hxK⟩

/-- A convex family on an open convex domain `C` is uniformly bounded and equi-Lipschitz
on every closed bounded subset of `C` if it is pointwise bounded above on `C' ⊆ C`, the
convex hull of the closure of `C'` contains `C`, and there is a common lower bound at one
point of `C`. -/
theorem family_bounds_of_isOpen_of_bddOnSubset
    {I : Type*} {C : Set E}
    (hCopen : IsOpen C) (hCconv : Convex ℝ C) (f : I → E → Real)
    (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C)
    (hC'hull : C ⊆ convexHull ℝ (closure C'))
    (hC'bdAbove : ∀ x ∈ C', BddAbove (Set.range fun i : I => f i x))
    (hexists_bddBelow : ∃ x ∈ C, BddBelow (Set.range fun i : I => f i x))
    {S : Set E} (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S)
    (hSsubset : S ⊆ C) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  have hScomp := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
  obtain ⟨δ, hδpos, hδsub⟩ := hScomp.exists_cthickening_subset_open hCopen hSsubset
  have hUbddK := family_uniformlyBoundedOnCompact_of_bddOnSubset
    hCopen hCconv f hfconv hC'sub hC'hull hC'bdAbove hexists_bddBelow
    hScomp.cthickening hδsub
  obtain ⟨M, hM⟩ := hUbddK.exists_abs_le
  exact family_bounds_of_abs_le_cthickening hfconv hδpos hδsub hM

/-- A pointwise bounded convex family on an open convex domain is uniformly bounded
and equi-Lipschitz on every closed bounded subset of the domain. -/
theorem family_bounds_of_isOpen_of_pointwiseBoundedOn
    {I : Type*} {C : Set E} (hCopen : IsOpen C) (hCconv : Convex ℝ C) (f : I → E → ℝ)
    (hfconv : ∀ i, ConvexOn ℝ C (f i)) (hfpt : Function.PointwiseBoundedOn f C)
    {S : Set E} (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S) (hSsubset : S ⊆ C) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hS : S = ∅ := subset_empty_iff.mp hSsubset
    subst S
    simp [Function.UniformlyBoundedOn, Function.EquiLipschitzRelativeTo]
  exact family_bounds_of_isOpen_of_bddOnSubset hCopen hCconv f hfconv Subset.rfl
    (subset_closure.trans (subset_convexHull ℝ (closure C)))
    (fun x hx ↦ (hfpt x hx).bddAbove) ⟨x₀, hx₀, (hfpt x₀ hx₀).bddBelow⟩
    hSclosed hSbdd hSsubset

/-- A convex family on a relatively open convex domain `C` is uniformly bounded and
equi-Lipschitz on every closed bounded subset of `C` if it is pointwise bounded above
on `C' ⊆ C`, the convex hull of the closure of `C'` contains `C`, and there is a common
lower bound at one point of `C`. -/
theorem family_bounds_of_bddOnSubset
    {I : Type*} {C : Set E} (hCopen : intrinsicInterior ℝ C = C)
    (hCconv : Convex ℝ C) (f : I → E → ℝ) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    {C' : Set E} (hC'sub : C' ⊆ C) (hC'hull : C ⊆ convexHull ℝ (closure C'))
    (hC'bdAbove : ∀ x ∈ C', BddAbove (range fun i : I ↦ f i x))
    (hexists_bddBelow : ∃ x ∈ C, BddBelow (range fun i : I ↦ f i x))
    {S : Set E} (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S) (hSsubset : S ⊆ C) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  obtain ⟨x₀, hx₀, hlower⟩ := hexists_bddBelow
  let A := affineSpan ℝ C
  let p : A := ⟨x₀, subset_affineSpan ℝ C hx₀⟩
  -- Local instance justification (proof-local temporary data): the lower-bound point inhabits the affine span, supplying the torsor instance needed to construct its isometric chart.
  have : Nonempty A := ⟨p⟩
  let φ := AffineIsometryEquiv.constVSub ℝ p
  let g : A.direction →ᵃ[ℝ] E := A.subtype.comp φ.symm.toAffineEquiv.toAffineMap
  have hg : Isometry g := isometry_subtype_coe.comp φ.symm.isometry
  have hgC (x : E) (hx : x ∈ C) : g (φ ⟨x, subset_affineSpan ℝ C hx⟩) = x := by
    change (↑(φ.symm (φ ⟨x, subset_affineSpan ℝ C hx⟩)) : E) = x
    simp
  have hopen : IsOpen (g ⁻¹' C) := by
    have hopenA : IsOpen ((↑) ⁻¹' C : Set A) := by
      apply subset_interior_iff_isOpen.mp
      intro q hq
      have hq' : (q : E) ∈ intrinsicInterior ℝ C := hCopen.symm ▸ hq
      obtain ⟨q', hq', heq⟩ := mem_intrinsicInterior.mp hq'
      exact (Subtype.ext heq : q' = q) ▸ hq'
    exact hopenA.preimage φ.symm.isometry.continuous
  have himage : g '' (g ⁻¹' C') = C' := by
    refine image_preimage_subset _ _ |>.antisymm ?_
    intro x hx
    refine ⟨φ ⟨x, subset_affineSpan ℝ C (hC'sub hx)⟩, ?_, hgC x (hC'sub hx)⟩
    change g (φ ⟨x, subset_affineSpan ℝ C (hC'sub hx)⟩) ∈ C'
    rw [hgC x (hC'sub hx)]
    exact hx
  have hhull : g ⁻¹' C ⊆ convexHull ℝ (closure (g ⁻¹' C')) := by
    intro z hz
    have hz' := hC'hull hz
    rw [← himage, hg.isClosedEmbedding.closure_image_eq, ← g.image_convexHull] at hz'
    obtain ⟨w, hw, heq⟩ := hz'
    exact hg.injective heq ▸ hw
  have hmodel := family_bounds_of_isOpen_of_bddOnSubset hopen (hCconv.affine_preimage g)
    (fun i z ↦ f i (g z)) (fun i ↦ (hfconv i).comp_affineMap g)
    (preimage_mono hC'sub) hhull (fun z hz ↦ hC'bdAbove (g z) hz)
    ⟨φ p, by
      change g (φ p) ∈ C
      rwa [hgC x₀ hx₀], by
      rw [hgC x₀ hx₀]
      exact hlower⟩
    (hSclosed.preimage hg.continuous) (hg.antilipschitzWith.isBounded_preimage hSbdd)
    (preimage_mono hSsubset)
  obtain ⟨⟨m, M, hbound⟩, ⟨L, hLip⟩⟩ := hmodel
  have lift_mem (x : E) (hx : x ∈ S) : φ ⟨x, subset_affineSpan ℝ C (hSsubset hx)⟩ ∈ g ⁻¹' S := by
    change g (φ ⟨x, subset_affineSpan ℝ C (hSsubset hx)⟩) ∈ S
    rwa [hgC x (hSsubset hx)]
  refine ⟨⟨m, M, ?_⟩, ⟨L, fun i ↦ LipschitzOnWith.of_dist_le_mul ?_⟩⟩
  · intro i x hx
    simpa only [hgC x (hSsubset hx)] using hbound i _ (lift_mem x hx)
  · intro x hx y hy
    let x' := φ ⟨x, subset_affineSpan ℝ C (hSsubset hx)⟩
    let y' := φ ⟨y, subset_affineSpan ℝ C (hSsubset hy)⟩
    have h := (hLip i).dist_le_mul x' (lift_mem x hx) y' (lift_mem y hy)
    rw [← hg.dist_eq x' y'] at h
    simpa only [x', y', hgC x (hSsubset hx), hgC y (hSsubset hy)] using h

/-- A pointwise bounded convex family on a relatively open convex domain is uniformly
bounded and equi-Lipschitz on every closed bounded subset of the domain. -/
theorem family_bounds_of_pointwiseBoundedOn
    {I : Type*} {C : Set E} (hCopen : intrinsicInterior ℝ C = C)
    (hCconv : Convex ℝ C) (f : I → E → ℝ) (hfconv : ∀ i, ConvexOn ℝ C (f i))
    (hfpt : Function.PointwiseBoundedOn f C)
    {S : Set E} (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S) (hSsubset : S ⊆ C) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hS : S = ∅ := subset_empty_iff.mp hSsubset
    subst S
    simp [Function.UniformlyBoundedOn, Function.EquiLipschitzRelativeTo]
  exact family_bounds_of_bddOnSubset hCopen hCconv f hfconv Subset.rfl
    (subset_closure.trans (subset_convexHull ℝ (closure C)))
    (fun x hx ↦ (hfpt x hx).bddAbove) ⟨x₀, hx₀, (hfpt x₀ hx₀).bddBelow⟩
    hSclosed hSbdd hSsubset

end ConvexOn
