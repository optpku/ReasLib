import ReasLib.Optimization.Algorithms.BCD.Convergence
import Mathlib.Tactic
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.BCDVariable
/-- Neither stepsize converges; the two blocks also use distinct values. -/
def firstStep (n : ℕ) : ℝ := if n%2=0 then 1/4 else 1/2
def secondStep (n : ℕ) : ℝ := if n%2=0 then 1/3 else 1/5

theorem firstStep_not_tendsto (a : ℝ) : ¬ Tendsto firstStep atTop (𝓝 a) := by
  intro h
  have heven : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hodd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h₁ : Tendsto (fun _ : ℕ => (1/4 : ℝ)) atTop (𝓝 a) := by
    simpa [Function.comp_def,firstStep,Nat.mul_mod] using h.comp heven
  have h₂ : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 a) := by
    simpa [Function.comp_def,firstStep,Nat.mul_mod,Nat.add_mod] using h.comp hodd
  have ha : (1/4 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds h₁
  have hb : (1/2 : ℝ) = a := tendsto_nhds_unique tendsto_const_nhds h₂
  norm_num at ha hb
  linarith

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {z : ℕ → WithLp 2 (E × F)}

/-- Actual terminal consumer with alternating unequal steps, in arbitrary Hilbert spaces. -/
theorem alternating_steps_critical_limit
    (ho : BCD.IsOrbit f g H firstStep secondStep z)
    (hf : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt f p.fst)
    (hg : ∀ p, MapClusterPt p atTop z → LowerSemicontinuousAt g p.snd)
    (hH : Differentiable ℝ H) (hL : LipschitzWith 1 (gradient H))
    (hcompact : IsCompact (closure (range z)))
    (hKL : ∀ p, MapClusterPt p atTop z → HasKLAt (BCD.objective f g H)
      (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q)) p)
    (hlower : BddBelow (range (fun n => BCD.objective f g H (z n)))) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p := by
  apply ho.tendsto_critical_of_block_steps (m := 1/5) (T := 1/2) hf hg hH hL
    (by norm_num) ?_ ?_ ?_ ?_ (by norm_num) hcompact hKL hlower
  all_goals intro k
  · dsimp [firstStep]; split_ifs <;> norm_num
  · dsimp [secondStep]; split_ifs <;> norm_num
  · dsimp [firstStep]; split_ifs <;> norm_num
  · dsimp [secondStep]; split_ifs <;> norm_num

/-- No upper stepsize bound is required for the cluster criticality layer. -/
theorem growing_steps_cluster_critical
    (ho : BCD.IsOrbit f g H (fun n => (n:ℝ)+1) (fun n => (n:ℝ)+2) z)
    {L : NNReal} (hH : Differentiable ℝ H) (hL : LipschitzWith L (gradient H))
    {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hs : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hp : MapClusterPt p atTop z) :
    0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p := by
  apply ho.isCritical_of_mapClusterPt_of_block_steps (m := 1) hH hL zero_lt_one
    (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k]) (fun k => by linarith [Nat.cast_nonneg (α := ℝ) k]) hf hg hs hp
end OptlibRecovery.BCDVariable

-- The value-transport core uses no inner product, normed scalar space or completeness.
example {ι X : Type*} [NormedAddCommGroup X] {l : Filter ι} {f : X → ℝ}
    {x a : ι → X} {t : ι → ℝ} {xStar : X} {M : ℝ}
    (hf : LowerSemicontinuousAt f xStar) (hx : Tendsto x l (𝓝 xStar))
    (ht : ∀ᶠ n in l, 0 < t n) (ha : ∀ᶠ n in l, ‖xStar-a n‖ ≤ M*t n)
    (hp : ∀ᶠ n in l, x n ∈ prox[(t n • f).toEReal] (a n)) :
    Tendsto (fun n => f (x n)) l (𝓝 (f xStar)) :=
  tendsto_value_of_eventually_mem_prox_of_scaled_center_bound hf hx ht ha hp
