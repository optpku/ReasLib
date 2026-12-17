/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicFourthRoot
public import ReasLib.Optimization.Algorithms.Newton.CubicInverseRoot
public import ReasLib.Analysis.Convex.StrongConvex.Seminorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Global entry bounds for cubic regularization

The model comparison is stated independently of the algorithm that
justifies it. There are two bounds, one using a radius for the iterates,
one using the initial distance alone.
-/

public section

namespace CubicComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {x : ℕ → E} {z : E} {K σ : ℝ}

/-- A comparison with arbitrary trial points, in original units. -/
@[expose] def Model (f : E → ℝ) (x : ℕ → E) (K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ y : E, f (x (k+1)) ≤ f y + K / 3 * ‖y - x k‖ ^ 3

/-- The gap in dimensionless units. -/
@[expose] noncomputable def gap (f : E → ℝ) (z : E) (σ K : ℝ) (w : E) :=
  2 * K ^ 2 / σ ^ 3 * (f w - f z)

theorem growth (hσ : 0 < σ) (hs : StrongConvexOn Set.univ σ f)
    (hz : IsMinOn f Set.univ z) (w : E) :
    (K * ‖w - z‖ / σ) ^ 2 ≤ gap f z σ K w := by
  have hg := hs.quadratic_growth_of_isMinOn_of_mem (Set.mem_univ z) hz w (Set.mem_univ w)
  unfold gap
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg K)]

theorem Model.step (h : Model f x K) (hσ : 0 < σ)
    (hs : StrongConvexOn Set.univ σ f) (z : E) (k : ℕ) :
    Comparison (gap f z σ K (x k)) (K * ‖x k - z‖ / σ) (gap f z σ K (x (k+1))) := by
  intro a ha
  have hc := hs.2 (Set.mem_univ (x k)) (Set.mem_univ z) (sub_nonneg.mpr ha.2) ha.1
    (by ring : 1 - a + a = 1)
  rw [smul_eq_mul, smul_eq_mul] at hc
  have ht := h k ((1 - a) • x k + a • z)
  rw [show (1 - a) • x k + a • z - x k = a • (z - x k) by module,
    norm_smul, Real.norm_of_nonneg ha.1, norm_sub_rev z] at ht
  have hi := ht.trans (add_le_add_left hc _)
  unfold gap
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg K)]

/-- A bound on distances is used only for steps in the initial phase, and
only while the objective gap exceeds the stated threshold. -/
theorem Model.entry_of_prefix (h : Model f x K) (hσ : 0 < σ) (hK : 0 < K)
    (hs : StrongConvexOn Set.univ σ f) (hz : IsMinOn f Set.univ z)
    {D : ℝ} (hd : 1 ≤ K * D / σ)
    (hb : ∀ k : ℕ, (k : ℝ) + 1 ≤ 3 * Real.sqrt (K * D / σ) →
      σ / 2 * D^2 < f (x k) - f z → ‖x k - z‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt (K * D / σ) ∧ K * ‖x k - z‖ / σ < 3 / 4 := by
  let s := Real.sqrt (K * D / σ)
  have hs' : 1 ≤ s := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd
  have he : s ^ 2 = K * D / σ := Real.sq_sqrt (by linarith)
  have hu (i : ℕ) (hi : (i : ℝ) + 1 ≤ 3 * s)
      (hg : s ^ 4 < gap f z σ K (x i)) : K * ‖x i - z‖ / σ ≤ s ^ 2 := by
    have ht : σ / 2 * D^2 < f (x i) - f z := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, he, gap] at hg
      field_simp at hg
      linarith only [hg]
    rw [he]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i hi ht) hK.le) hσ.le
  obtain ⟨n, hn, hg⟩ := high_phase_of_prefix
    (Q := fun i => gap f z σ K (x i)) (U := fun i => K * ‖x i - z‖ / σ)
    hs' (fun _ => by positivity) (fun i => growth hσ hs hz (x i)) (h.step hσ hs z) hu
  obtain ⟨j, hj, ht⟩ := low_phase_three_quarters
    (Q := fun i => gap f z σ K (x (n+i))) (U := fun i => K * ‖x (n+i) - z‖ / σ)
    (show 0 ≤ s from Real.sqrt_nonneg _) (fun _ => by positivity)
    (fun i => growth hσ hs hz _) (fun i => h.step hσ hs z (n+i)) hg
  refine ⟨n+j, ?_, ht⟩
  change ((n+j : ℕ) : ℝ) ≤ 25 / 4 * s
  push_cast
  linarith only [hn, hj]

/-- Two phases, including both boundary crossings and the first iteration. -/
theorem Model.entry_three_quarters (h : Model f x K) (hσ : 0 < σ) (hK : 0 < K)
    (hs : StrongConvexOn Set.univ σ f) (hz : IsMinOn f Set.univ z)
    {D : ℝ} (hd : 1 ≤ K * D / σ) (hb : ∀ k, ‖x k - z‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt (K * D / σ) ∧ K * ‖x k - z‖ / σ < 3 / 4 :=
  h.entry_of_prefix hσ hK hs hz hd fun k _ _ => hb k

/-- Uniform radius estimate with a unit target. -/
theorem Model.entry (h : Model f x K) (hσ : 0 < σ) (hK : 0 < K)
    (hs : StrongConvexOn Set.univ σ f) (hz : IsMinOn f Set.univ z)
    {D : ℝ} (hd : 1 ≤ K * D / σ) (hb : ∀ k, ‖x k - z‖ ≤ D) :
    ∃ k : ℕ, (k : ℝ) ≤ 25 / 4 * Real.sqrt (K * D / σ) ∧ K * ‖x k - z‖ / σ < 1 := by
  obtain ⟨k, hc, hu⟩ := h.entry_three_quarters hσ hK hs hz hd hb
  exact ⟨k, hc, by linarith⟩

/-- An independent bound without any radius or sublevel-set assumption. -/
theorem Model.entry_initial_three_quarters (h : Model f x K) (hσ : 0 < σ) (hK : 0 < K)
    (hs : StrongConvexOn Set.univ σ f) (hz : IsMinOn f Set.univ z) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 13 / 4 *
        Real.sqrt (Real.sqrt (2 / 3 * (K * ‖x 0 - z‖ / σ) ^ 3)) ∧ K * ‖x k - z‖ / σ < 3 / 4 := by
  let y := 2 / 3 * (K * ‖x 0 - z‖ / σ) ^ 3
  have he : Real.sqrt (Real.sqrt y) ^ 4 = y := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (show 0 ≤ y by unfold y; positivity)]
  have hg := (h.step hσ hs z 0).full
  obtain ⟨j, hj, ht⟩ := low_phase_three_quarters
    (Q := fun i => gap f z σ K (x (1+i))) (U := fun i => K * ‖x (1+i) - z‖ / σ)
    (Real.sqrt_nonneg (Real.sqrt y)) (fun _ => by positivity)
    (fun i => growth hσ hs hz _) (fun i => h.step hσ hs z (1+i)) (hg.trans he.ge)
  exact ⟨1+j, by push_cast; exact add_le_add le_rfl hj, ht⟩

/-- An independent bound without any radius or sublevel-set assumption. -/
theorem Model.entry_initial (h : Model f x K) (hσ : 0 < σ) (hK : 0 < K)
    (hs : StrongConvexOn Set.univ σ f) (hz : IsMinOn f Set.univ z) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 13 / 4 *
        Real.sqrt (Real.sqrt (2 / 3 * (K * ‖x 0 - z‖ / σ) ^ 3)) ∧ K * ‖x k - z‖ / σ < 1 := by
  obtain ⟨k, hc, hu⟩ := h.entry_initial_three_quarters hσ hK hs hz
  exact ⟨k, hc, by linarith⟩

end CubicComparison
