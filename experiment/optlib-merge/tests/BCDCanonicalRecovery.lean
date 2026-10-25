import ReasLib.Optimization.Algorithms.BCD.Convergence
import Lean
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.BCD027
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {L : NNReal} {t : ℝ} {z : ℕ → WithLp 2 (E × F)}
/-- Recover the complete previously accepted type, retaining its original extra hypothesis. -/
theorem old_subgradient_bound
    (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hstep : t * L < 1) :
    ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ v ∈ innerProductFrechetSubdifferentialAt
      (BCD.objective f g H) (z (k+1)), ‖v‖ ≤ b * ‖z (k+1)-z k‖ := by
  clear hstep
  exact horbit.exists_frechet_subgradient_bound hH hLip ht
/-- Recover the old cluster theorem at exactly the same supplied cluster point. -/
theorem old_cluster_critical
    (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H))
    (ht : 0 < t) (hsmall : t * L < 1) {p : WithLp 2 (E × F)}
    (hf : LowerSemicontinuousAt f p.fst) (hg : LowerSemicontinuousAt g p.snd)
    (hstep : Tendsto (fun k => ‖z (k+1)-z k‖) atTop (𝓝 0))
    (hp : MapClusterPt p atTop z) :
    0 ∈ innerProductLimitingSubdifferentialAt (BCD.objective f g H) p := by
  clear hsmall
  exact horbit.isCritical_of_mapClusterPt hH hLip ht hf hg hstep hp
/-- The upgraded error bound applies to arbitrary positive steps, even large ones. -/
example (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith L (gradient H)) (ht : 0 < t) :
    ∃ b : ℝ, 0 < b ∧ ∀ k, ∃ v ∈ innerProductFrechetSubdifferentialAt
      (BCD.objective f g H) (z (k+1)), ‖v‖ ≤ b * ‖z (k+1)-z k‖ :=
  horbit.exists_frechet_subgradient_bound hH hLip ht
/-- With zero coupling Lipschitz constant, every positive step is a descent step. -/
example (horbit : BCD.IsOrbit f g H (fun _ => t) (fun _ => t) z)
    (hH : Differentiable ℝ H) (hLip : LipschitzWith 0 (gradient H)) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ ∀ k, a * ‖z (k+1)-z k‖^2 ≤
      BCD.objective f g H (z k)-BCD.objective f g H (z (k+1)) := by
  apply horbit.sufficient_descent hH hLip ht
  simp
end OptlibRecovery.BCD027
open Lean Elab Command Meta
run_cmd liftTermElabM do
  let mut entries : Array Json := #[]
  for n in [``OptlibRecovery.BCD027.old_subgradient_bound,``OptlibRecovery.BCD027.old_cluster_critical] do
    let ci ← getConstInfo n
    let axs ← collectAxioms n
    entries := entries.push (Json.mkObj [("name",toJson n.toString),
      ("type_expr",toJson (reprStr ci.type)),("axioms",toJson (axs.map Name.toString))])
  IO.FS.writeFile "experiment/optlib-merge/runtime/bcd-027/old-type-recoveries.json" (toJson entries).pretty
