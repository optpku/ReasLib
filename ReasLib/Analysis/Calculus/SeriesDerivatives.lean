/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Termwise differentiation of a power series inside its ball of convergence

After recentering at the evaluation point, the degree `k` coefficient has
one contribution from each original degree ≥ `k`. Isolating each homogeneous
part identifies that contribution with the corresponding derivative.
-/

public section

noncomputable section

open Filter Finset Metric
open scoped ENNReal

namespace FormalMultilinearSeries

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  (p : FormalMultilinearSeries 𝕜 E F) {x : E}

private def degree (m : ℕ) : FormalMultilinearSeries 𝕜 E F :=
  fun n => if n = m then p n else 0

omit [CompleteSpace F] in
private theorem radius_le_degree (m : ℕ) : p.radius ≤ (p.degree m).radius := by
  apply radius_le_of_le
  intro i
  by_cases h : i = m <;> simp [degree,h]

omit [CompleteSpace F] in
private theorem degree_sum (m : ℕ) :
    (p.degree m).sum = fun x => p m (fun _ => x) := by
  funext y
  rw [FormalMultilinearSeries.sum, tsum_eq_single m]
  · simp [degree]
  · intro n hn
    simp [degree, hn]

omit [CompleteSpace F] in
private theorem degree_series (m k l : ℕ) (x : E) :
    ((p.degree m).changeOriginSeries k l) (fun _ => x) =
      if k+l = m then (p.changeOriginSeries k l) (fun _ => x) else 0 := by
  by_cases h : k+l = m
  · simp [changeOriginSeries, changeOriginSeriesTerm, degree, h]
  · simp [changeOriginSeries, changeOriginSeriesTerm, degree, h]

private theorem sum_degrees (hx : (‖x‖₊ : ℝ≥0∞) < p.radius) (k : ℕ) :
    HasSum (fun m => (p.degree m).changeOrigin x k) (p.changeOrigin x k) := by
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero, sub_zero]
  · have hm : x ∈ eball (0:E) (p.changeOriginSeries k).radius := by
      simpa [mem_eball, edist_zero_right] using! hx.trans_le (p.le_changeOriginSeries_radius k)
    refine ((p.changeOriginSeries k).hasSum hm).congr_fun ?_
    intro n
    dsimp only [changeOrigin, FormalMultilinearSeries.sum]
    rw [tsum_eq_single n]
    · simp [degree_series, add_comm n k]
    · intro i hi
      rw [degree_series, if_neg (by omega)]
  · intro m hm
    have h := mem_range.mp hm
    dsimp only [changeOrigin, FormalMultilinearSeries.sum]
    refine (hasSum_zero.congr_fun ?_).tsum_eq
    intro i
    rw [degree_series, if_neg (by omega)]

/-- Termwise iterated Fréchet differentiation at every interior point of the
convergence ball. The directions may be different. -/
theorem hasSum_iteratedFDeriv_diag (hx : (‖x‖₊ : ℝ≥0∞) < p.radius)
    {k : ℕ} (v : Fin k → E) :
    HasSum (fun m => iteratedFDeriv 𝕜 k (fun y => p m (fun _ => y)) x v)
      (iteratedFDeriv 𝕜 k p.sum x v) := by
  have shift (q : FormalMultilinearSeries 𝕜 E F) (h : (‖x‖₊ : ℝ≥0∞) < q.radius) :
      iteratedFDeriv 𝕜 k q.sum x v =
        ∑ σ : Equiv.Perm (Fin k), q.changeOrigin x k (fun i => v (σ i)) := by
    have h' := (q.hasFPowerSeriesOnBall (lt_of_le_of_lt bot_le h)).changeOrigin h
    rw [zero_add] at h'
    exact h'.iteratedFDeriv_eq_sum_of_completeSpace _
  have hs : ∀ σ : Equiv.Perm (Fin k),
      HasSum (fun m => (p.degree m).changeOrigin x k (fun i => v (σ i)))
        (p.changeOrigin x k (fun i => v (σ i))) := fun σ =>
    (ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin k => E) F (fun i => v (σ i))).hasSum
      (sum_degrees p hx k)
  rw [shift p hx]
  refine (hasSum_sum (s := univ) (fun i _ => hs i)).congr_fun ?_
  intro m
  rw [← p.degree_sum m, shift _ (hx.trans_le (p.radius_le_degree m))]

end FormalMultilinearSeries
