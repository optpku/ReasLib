import experiment.«optlib-merge».tests.Polish028Recovery
import ReasLib.Optimization.Algorithms.BCD.Convergence
noncomputable section
open Set Filter Topology
section
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)}
variable (ho : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
variable (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
variable (ht : 0 < t) (hstep : t * L < 1)
-- Neither descent nor relative error needs properness, boundedness or KL.
example : ∃ a : ℝ, 0 < a ∧ ∀ k, a * ‖z (k+1)-z k‖^2 ≤
    BCD.objective f g H (z k)-BCD.objective f g H (z (k+1)) :=
  ho.sufficient_descent hH hLip ht hstep
example (hb : BddBelow (range (BCD.objective f g H))) :
    Summable (fun k => ‖z (k+1)-z k‖^2) := OptlibRecovery.Polish028.old_bcd_summable_step_squares ho hH hLip ht hstep hb
example : ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ v ∈ innerProductFrechetSubdifferentialAt
    (BCD.objective f g H) (z (k+1)), ‖v‖ ≤ b * ‖z (k+1)-z k‖ :=
  ho.exists_frechet_subgradient_bound hH hLip ht
variable [ProperSpace E] [ProperSpace F]
variable (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
variable (hb : Bornology.IsBounded (range z))
variable (hk : ∀ p, innerProductLimitingSubdifferentialAt (BCD.objective f g H) p ≠ ∅ →
  HasKLAt (BCD.objective f g H)
    (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (BCD.objective f g H) q)) p)
variable (hl : BddBelow (range (BCD.objective f g H)))
example : Summable (fun k => ‖z (k+1)-z k‖) :=
  OptlibRecovery.Polish028.old_bcd_summable_steps ho hf hg hH hLip ht hstep hb hk hl
example : ∃ p, Tendsto z atTop (𝓝 p) ∧
    0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p :=
  OptlibRecovery.Polish028.old_bcd_tendsto_critical ho hf hg hH hLip ht hstep hb hk hl
-- Explicit boundary case: a zero Lipschitz constant is admissible.
example (ho0 : BCD.IsOrbit f g H (fun _ => (1 : ℝ)) (fun _ => 1) z)
    (hlip0 : LipschitzWith 0 (gradient H)) :
    ∃ p, Tendsto z atTop (𝓝 p) ∧
      0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p :=
  OptlibRecovery.Polish028.old_bcd_tendsto_critical ho0 hf hg hH hlip0 (by norm_num) (by norm_num) hb hk hl
end
