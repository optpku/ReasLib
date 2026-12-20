/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Real.Sqrt

/-!
# Primal-dual gap bounds

The infimum and supremum of the two slices through a feasible pair are
ordered by the value at that pair. Under weak duality, the sum of the primal
and dual deviations is nonnegative and bounded by the primal-dual gap.

The module bounds the gap using smoothing biases or residual certificates.
For symmetric smoothing, the two budget contributions reduce to a multiple
of the geometric mean of the budgets. Stagewise residual bounds tending to
zero imply convergence of the corresponding gaps to zero.
-/

namespace ReasLib.Optimization.Duality

universe u v


/-- At a feasible pair `(x, y)`, the infimum of the primal slice at `y` is bounded
above by the supremum of the dual slice at `x`, provided the respective slices
are bounded below and above. -/
public theorem sInf_slice_le_sSup_slice {X : Type u} {Y : Type v}
    {Q : Set X} {R : Set Y} (F : X → Y → ℝ) {x : X} {y : Y}
    (hx : x ∈ Q) (hy : y ∈ R)
    (hbelow : BddBelow ((fun z => F z y) '' Q))
    (habove : BddAbove (F x '' R)) :
    sInf ((fun z => F z y) '' Q) ≤ sSup (F x '' R) :=
  (csInf_le hbelow ⟨x, hx, rfl⟩).trans (le_csSup habove ⟨y, hy, rfl⟩)

/-- For positive `D₁` and `D₂`, scaling the first weighted ratio term by `D₁`
replaces its square-root factor `√(D₂ / D₁)` with `√(D₁ * D₂)`. -/
private lemma first_smoothing_contribution_eq
    {D₁ D₂ lambda₁ opNorm12 : ℝ}
    (_hD₁ : 0 < D₁) (hD₂ : 0 < D₂) :
    (lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁)) * D₁ =
      lambda₁ * opNorm12 * Real.sqrt (D₁ * D₂) := by
  calc
    (lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁)) * D₁ =
        lambda₁ * opNorm12 * (Real.sqrt (D₂ / D₁) * D₁) := by
      rw [mul_assoc]
    _ = lambda₁ * opNorm12 * Real.sqrt (D₂ * D₁) := by
      rw [Real.sqrt_div_mul_eq_sqrt_mul hD₂.le]
    _ = lambda₁ * opNorm12 * Real.sqrt (D₁ * D₂) := by
      rw [mul_comm D₂ D₁]

/-- For positive `D₁` and `D₂`, scaling the second weighted ratio term by `D₂`
replaces its square-root factor `√(D₁ / D₂)` with `√(D₁ * D₂)`. -/
private lemma second_smoothing_contribution_eq
    {D₁ D₂ lambda₂ opNorm12 : ℝ}
    (hD₁ : 0 < D₁) (_hD₂ : 0 < D₂) :
    (lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂)) * D₂ =
      lambda₂ * opNorm12 * Real.sqrt (D₁ * D₂) := by
  calc
    (lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂)) * D₂ =
        lambda₂ * opNorm12 * (Real.sqrt (D₁ / D₂) * D₂) := by
      rw [mul_assoc]
    _ = lambda₂ * opNorm12 * Real.sqrt (D₁ * D₂) := by
      rw [Real.sqrt_div_mul_eq_sqrt_mul hD₁.le]

/-- For positive `D₁` and `D₂`, the smoothing parameters
`μ₁ = lambda₁ * opNorm12 * √(D₂ / D₁)` and `μ₂ = lambda₂ * opNorm12 * √(D₁ / D₂)`
give the budget `μ₁ * D₁ + μ₂ * D₂ = (lambda₁ + lambda₂) * opNorm12 * √(D₁ * D₂)`. -/
public theorem smoothing_budget_eq_geometric_mean
    {D₁ D₂ lambda₁ lambda₂ μ₁ μ₂ opNorm12 : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hμ₁ : μ₁ = lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁))
    (hμ₂ : μ₂ = lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂)) :
    μ₁ * D₁ + μ₂ * D₂ = (lambda₁ + lambda₂) * opNorm12 * Real.sqrt (D₁ * D₂) := by
  -- Normalize both contributions to the same geometric-mean scale and factor it out.
  rw [hμ₁, hμ₂, first_smoothing_contribution_eq hD₁ hD₂,
    second_smoothing_contribution_eq hD₁ hD₂]
  ring

/-- For positive `D₁` and `D₂`, suppose the smoothing parameters are
`μ₁ = lambda₁ * opNorm12 * √(D₂ / D₁)` and
`μ₂ = lambda₂ * opNorm12 * √(D₁ / D₂)`. If the pointwise primal-dual gap
`f xBar - φ uBar` is at most `μ₁ * D₁ + μ₂ * D₂`, it is at most
`(lambda₁ + lambda₂) * opNorm12 * √(D₁ * D₂)`. -/
public theorem gap_le_symmetric_smoothing_bound
    {X : Type u} {U : Type v}
    {f : X → ℝ} {φ : U → ℝ} {xBar : X} {uBar : U}
    {D₁ D₂ lambda₁ lambda₂ μ₁ μ₂ opNorm12 : ℝ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hμ₁ : μ₁ = lambda₁ * opNorm12 * Real.sqrt (D₂ / D₁))
    (hμ₂ : μ₂ = lambda₂ * opNorm12 * Real.sqrt (D₁ / D₂))
    (hgap : f xBar - φ uBar ≤ μ₁ * D₁ + μ₂ * D₂) :
    f xBar - φ uBar ≤ (lambda₁ + lambda₂) * opNorm12 * Real.sqrt (D₁ * D₂) := by
  rw [smoothing_budget_eq_geometric_mean hD₁ hD₂ hμ₁ hμ₂] at hgap
  exact hgap

variable {E : Type u} {U : Type v} {α : Type*} [AddCommGroup α] [Preorder α]
  [AddLeftMono α] [AddRightMono α]

/-- Under the pointwise primal lower bound `fStar ≤ f xN`, dual upper bound
`φ uHat ≤ φStar`, and weak duality `φStar ≤ fStar`, the sum of the primal and dual
deviations lies in the closed interval from zero to the primal-dual gap
`f xN - φ uHat`. If this gap is at most the residual `rN`, the conclusion also
records that upper bound. The two local bounds make the deviations nonnegative,
and the gap exceeds their sum by the nonnegative difference `fStar - φStar`. -/
public theorem decomposition_mem_Icc_and_gap_le
    {f : E → α} {φ : U → α} {xN : E} {uHat : U} {fStar φStar rN : α}
    (h_primal : fStar ≤ f xN) (h_dual : φ uHat ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)
    (h_gap : f xN - φ uHat ≤ rN) :
    (f xN - fStar) + (φStar - φ uHat) ∈ Set.Icc 0 (f xN - φ uHat) ∧
      f xN - φ uHat ≤ rN := by
  have h_primal_gap : 0 ≤ f xN - fStar := sub_nonneg.mpr h_primal
  have h_dual_gap : 0 ≤ φStar - φ uHat := sub_nonneg.mpr h_dual
  have h_nonneg : 0 ≤ (f xN - fStar) + (φStar - φ uHat) :=
    add_nonneg h_primal_gap h_dual_gap
  have h_le_gap : (f xN - fStar) + (φStar - φ uHat) ≤ f xN - φ uHat := by
    calc
      (f xN - fStar) + (φStar - φ uHat) = (f xN - φ uHat) + (φStar - fStar) := by
        abel
      _ ≤ (f xN - φ uHat) + 0 := by
        exact add_le_add_right (sub_nonpos.mpr h_weak_duality) (f xN - φ uHat)
      _ = f xN - φ uHat := by simp
  refine ⟨?_, h_gap⟩
  rw [Set.mem_Icc]
  exact ⟨h_nonneg, h_le_gap⟩

/-- Suppose the smoothed primal value `fμ₂ μ₂ x` is bounded below by `f x - μ₂ * D2`
for every `μ₂` and `x`. If at each stage `k` the smoothed value at `barx k` and parameter
`4 * L2phi / ((k + 1) * (k + 2))` is at most the dual value `φ (baru k)`, then the
primal-dual gap `f (barx k) - φ (baru k)` is at most `4 * L2phi * D2 / ((k + 1) * (k + 2))`. -/
public theorem gap_le_inverse_quadratic_of_smoothed_le
    {X : Type u} {U : Type v} {f : X → ℝ} {φ : U → ℝ} {fμ₂ : ℝ → X → ℝ}
    {barx : ℕ → X} {baru : ℕ → U} {L2phi D2 : ℝ}
    (happrox : ∀ μ₂ x, f x - μ₂ * D2 ≤ fμ₂ μ₂ x)
    (hscheme :
      ∀ k : ℕ,
        fμ₂ ((4 * L2phi) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) (barx k) ≤ φ (baru k))
    (k : ℕ) :
    f (barx k) - φ (baru k) ≤
      (4 * L2phi * D2) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  let μk : ℝ := (4 * L2phi) / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have h_shifted : f (barx k) - μk * D2 ≤ φ (baru k) :=
    (happrox μk (barx k)).trans (hscheme k)
  have h_gap : f (barx k) - φ (baru k) ≤ μk * D2 :=
    sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp h_shifted)
  simpa only [μk, div_mul_eq_mul_div] using h_gap

/-- If the smoothed primal value `fμ₂ xBar` is at least `f xBar - μ₂ * D₂`,
lies between `φ uBar` and `f xBar`, and has residual smoothed gap
`fμ₂ xBar - φ uBar` at most `r`, then the primal-dual gap `f xBar - φ uBar`
lies in the closed interval `[0, μ₂ * D₂ + r]`. -/
public theorem gap_mem_Icc_of_smoothed_lower_approximation
    {Q₁ : Type u} {Q₂ : Type v}
    {f fμ₂ : Q₁ → ℝ} {φ : Q₂ → ℝ} {μ₂ D₂ r : ℝ}
    {xBar : Q₁} {uBar : Q₂}
    (happrox : f xBar - μ₂ * D₂ ≤ fμ₂ xBar)
    (hφ_le : φ uBar ≤ fμ₂ xBar) (hresidual : fμ₂ xBar - φ uBar ≤ r)
    (hsmoothed_le : fμ₂ xBar ≤ f xBar) :
    f xBar - φ uBar ∈ Set.Icc 0 (μ₂ * D₂ + r) := by
  have hsmoothing_defect : f xBar - fμ₂ xBar ≤ μ₂ * D₂ := by
    linarith
  refine Set.mem_Icc.mpr ⟨sub_nonneg.mpr (le_trans hφ_le hsmoothed_le), ?_⟩
  linarith

section

open Filter

variable {E : Type u} {U : Type v} {P : Set E}
variable (δ : ℕ → E → ℝ) (hatf : ℕ → ℝ) (φ : U → ℝ) (uHat : ℕ → U)
variable (fStar φStar : ℝ) (r : ℕ → ℝ)
variable
    (h_primal_lower : ∀ N, fStar ≤ hatf N)
    (h_dual_upper_uHat : ∀ N, φ (uHat N) ≤ φStar)
    (h_weak_duality : φStar ≤ fStar)

include h_primal_lower h_dual_upper_uHat h_weak_duality

/-- Under the primal lower bound, dual upper bound, and weak duality, the sum of the primal
and dual deviations at each stage lies in the closed interval from zero to the primal-dual gap.
If the gap is bounded by the certificate supremum `sSup (δ N '' P)` and that supremum is at most
`r N`, then the gap is also at most `r N`. -/
public theorem decomposition_mem_Icc_and_gap_le_of_certificate_sSup
    (h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
    (h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
    (N : ℕ) :
    (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
      hatf N - φ (uHat N) ≤ r N := by
  exact decomposition_mem_Icc_and_gap_le (f := hatf) (φ := φ) (xN := N) (uHat := uHat N)
    (h_primal_lower N) (h_dual_upper_uHat N) h_weak_duality
    (le_trans (h_gap_le_sSup_delta N) (h_sSup_delta_le N))

/-- Under the primal lower bound, dual upper bound, and weak duality, suppose each stage's
primal-dual gap is bounded by an attained certificate maximum `δMax N` with `δMax N ≤ r N`.
Then the sum of the primal and dual deviations lies in the closed interval from zero to the gap,
and the gap is at most `r N`. -/
public theorem decomposition_mem_Icc_and_gap_le_of_certificate_max
    (δMax : ℕ → ℝ)
    (hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
    (h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
    (h_δMax_le : ∀ N, δMax N ≤ r N)
    (N : ℕ) :
    (hatf N - fStar) + (φStar - φ (uHat N)) ∈ Set.Icc 0 (hatf N - φ (uHat N)) ∧
      hatf N - φ (uHat N) ≤ r N := by
  have h_gap_le_sSup_delta : ∀ n, hatf n - φ (uHat n) ≤ sSup (δ n '' P) := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_gap_le_δMax n
  have h_sSup_delta_le : ∀ n, sSup (δ n '' P) ≤ r n := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_δMax_le n
  exact decomposition_mem_Icc_and_gap_le_of_certificate_sSup
    δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
    h_gap_le_sSup_delta h_sSup_delta_le N

/-- Under the primal lower bound, dual upper bound, and weak duality, the stagewise
primal-dual gap converges to zero if it is bounded by the certificate supremum and the supremum
is bounded by a residual sequence `r` converging to zero. -/
public theorem gap_tendsto_zero_of_certificate_sSup
    (h_gap_le_sSup_delta : ∀ N, hatf N - φ (uHat N) ≤ sSup (δ N '' P))
    (h_sSup_delta_le : ∀ N, sSup (δ N '' P) ≤ r N)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0) := by
  have h_step (N : ℕ) :=
    decomposition_mem_Icc_and_gap_le_of_certificate_sSup
      δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
      h_gap_le_sSup_delta h_sSup_delta_le N
  refine squeeze_zero ?_ (fun N ↦ (h_step N).2) hr_tendsto
  intro N
  have h_mem := Set.mem_Icc.mp (h_step N).1
  exact le_trans h_mem.1 h_mem.2

/-- Under the primal lower bound, dual upper bound, and weak duality, the stagewise
primal-dual gap converges to zero if it is bounded by attained certificate maxima `δMax N`
which are themselves bounded above by a residual sequence `r` converging to zero. -/
public theorem gap_tendsto_zero_of_certificate_max
    (δMax : ℕ → ℝ)
    (hδMax : ∀ N, IsGreatest (δ N '' P) (δMax N))
    (h_gap_le_δMax : ∀ N, hatf N - φ (uHat N) ≤ δMax N)
    (h_δMax_le : ∀ N, δMax N ≤ r N)
    (hr_tendsto : Tendsto r atTop (nhds 0)) :
    Tendsto (fun N ↦ hatf N - φ (uHat N)) atTop (nhds 0) := by
  have h_gap_le_sSup_delta : ∀ n, hatf n - φ (uHat n) ≤ sSup (δ n '' P) := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_gap_le_δMax n
  have h_sSup_delta_le : ∀ n, sSup (δ n '' P) ≤ r n := by
    intro n
    simpa [(hδMax n).csSup_eq] using h_δMax_le n
  exact gap_tendsto_zero_of_certificate_sSup
    δ hatf φ uHat fStar φStar r h_primal_lower h_dual_upper_uHat h_weak_duality
    h_gap_le_sSup_delta h_sSup_delta_le hr_tendsto

end

end ReasLib.Optimization.Duality
