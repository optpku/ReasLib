import ReasLib.Analysis.KurdykaLojasiewicz.Uniform
import Mathlib.Tactic
noncomputable section
open Set Filter Topology BigOperators
namespace OptlibRecovery.ERealKL
example {X : Type*} [TopologicalSpace X] {f : X → ℝ} {slope : X → ENNReal} {x : X}
    (h : HasKLAt f slope x) : HasKLAtEReal (fun y => (f y:EReal)) slope x :=
  hasKLAtEReal_coe_iff.mpr h
example : ¬ HasKLAtEReal (fun _ : ℝ => (⊤:EReal)) (fun _ => 1) 0 := by
  rintro ⟨a,ha,_⟩
  exact EReal.coe_ne_top a ha.symm
example : ¬ HasKLAtEReal (fun _ : ℝ => (⊥:EReal)) (fun _ => 1) 0 := by
  rintro ⟨a,ha,_⟩
  exact EReal.coe_ne_bot a ha.symm

private noncomputable def constrainedRamp (x : ℝ) : EReal := if 0 ≤ x then ((x-2:ℝ):EReal) else ⊤
private noncomputable def rampSlope (x : ℝ) : ENNReal := if 0 ≤ x then 1 else 0
-- Negative base value detects why nonfinite chart fillers must equal the base.
private theorem ramp_kl : HasKLAtEReal constrainedRamp rampSlope 0 := by
  refine ⟨-2,by norm_num [constrainedRamp],4,by norm_num,univ,univ_mem,fun r => r,?_,?_⟩
  · simpa only [one_mul] using IsKLDesingularizer.linear (by norm_num : 0 < (1:ℝ)) 4
  · intro y _ b hb _
    by_cases hy : 0 ≤ y
    · simp [rampSlope,hy]
    · have he : (⊤:EReal) = (b:EReal) := by simpa only [constrainedRamp,if_neg hy] using hb
      exact (EReal.coe_ne_top b he.symm).elim

-- Uniformization supplies an actual positive-band point and, in the same
-- neighborhood, an infinite-valued point with slope zero.
example : ∃ ε > 0, ∃ η > 0, ∃ φ, IsKLDesingularizer φ η ∧
    ∃ y : ℝ, y ∈ Metric.thickening ε ({0}:Set ℝ) ∧ 0 < y ∧ y < η ∧
      constrainedRamp y = ((y-2:ℝ):EReal) ∧
      1 ≤ ENNReal.ofReal (deriv φ y)*rampSlope y ∧
      -ε/2 ∈ Metric.thickening ε ({0}:Set ℝ) ∧
      constrainedRamp (-ε/2) = ⊤ ∧ rampSlope (-ε/2) = 0 := by
  obtain ⟨ε,hε,η,hη,φ,hφ,hineq⟩ :=
    isCompact_singleton.exists_uniform_kl_inequality_ereal (Ω := ({0}:Set ℝ)) (F := constrainedRamp) (slope := rampSlope) (ℓ := -2)
      (fun x hx => by rw [mem_singleton_iff] at hx;subst x;exact ramp_kl)
      (fun x hx => by rw [mem_singleton_iff.mp hx];norm_num [constrainedRamp])
  let y := min ε η/2
  have hy : 0 < y := div_pos (lt_min hε hη) (by norm_num)
  have hyε : y < ε := by dsimp [y];linarith [min_le_left ε η]
  have hyη : y < η := by dsimp [y];linarith [min_le_right ε η]
  have hymem : y ∈ Metric.thickening ε ({0}:Set ℝ) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨0,by simp,?_⟩
    simpa only [Real.dist_eq,sub_zero,abs_of_pos hy] using hyε
  have hF : constrainedRamp y = ((y-2:ℝ):EReal) := by simp only [constrainedRamp,if_pos hy.le]
  have hh := hineq y hymem (y-2) hF (by constructor <;> linarith)
  have hneg : -ε/2 < 0 := by linarith
  refine ⟨ε,hε,η,hη,φ,hφ,y,hymem,hy,hyη,hF,?_,?_,?_,?_⟩
  · simpa only [sub_neg_eq_add,sub_add_cancel] using hh
  · rw [Metric.mem_thickening_iff]
    refine ⟨0,by simp,?_⟩
    rw [Real.dist_eq,sub_zero,abs_of_neg hneg]
    linarith
  · simp only [constrainedRamp,if_neg (not_le.mpr hneg)]
  · simp only [rampSlope,if_neg (not_le.mpr hneg)]
end OptlibRecovery.ERealKL
