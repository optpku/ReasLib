import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealCluster
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
-- No full-trajectory convergence or step upper bound is supplied.
theorem growing_steps_cluster_weakStar {f : E → ℝ} {g : E → EReal} {L : NNReal}
    {z : ℕ → E} {p : E} (hf : is_l_smooth_on f univ L)
    (hs : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0))
    (hc : MapClusterPt p atTop z) (hg : LowerSemicontinuousAt g p)
    (hfinite : ∃ r : ℝ, g p = (r:EReal))
    (hp : ∀ (n : ℕ), z (n+1) ∈ prox[fun u => (((n:ℝ)+1 : ℝ):EReal)*g u]
      (z n-((n:ℝ)+1) • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ weakStarLimitingSubdifferential (fun u => g u+(f u:EReal)) p :=
  strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential _ _
    (hf.proximal_gradient_critical_of_mapClusterPt_ereal (m := 1) zero_lt_one
      (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]) hs hc hg hfinite hp)

-- Closed constraints only; the initial iterate need not be feasible.
theorem projected_cluster_critical {f : E → ℝ} {C : Set E} {L : NNReal}
    {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m : ℝ}
    (hf : is_l_smooth_on f univ L) (hC : IsClosed C) (hm : 0 < m)
    (ht : ∀ n, m ≤ t n) (hs : Tendsto (fun n => ‖z (n+1)-z n‖) atTop (𝓝 0))
    (hc : MapClusterPt p atTop z)
    (hp : ∀ n, z (n+1) ∈ P[C] (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => extendedIndicator C u+(f u:EReal)) p := by
  have hpC : p ∈ C := hC.mem_of_mapClusterPt hc (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [Nat.sub_add_cancel hn] using (mem_projection_mapping_iff.mp (hp (n-1))).1)
  apply hf.proximal_gradient_critical_of_mapClusterPt_ereal hm ht hs hc
    (hC.lowerSemicontinuous_extendedIndicator p) ⟨0,by simpa using extendedIndicator_of_mem hpC⟩
  intro n
  have he : (fun u => (t n:EReal)*extendedIndicator C u) = extendedIndicator C := by
    funext u
    by_cases hu : u ∈ C
    · simp [extendedIndicator_of_mem hu]
    · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos
        (EReal.coe_pos.mpr (lt_of_lt_of_le hm (ht n)))]
  rw [he,prox_extendedIndicator_eq_projection_mapping C ⟨p,hpC⟩]
  exact hp n

-- The two point sequences below are not consecutive iterates of a single orbit:
-- x_n=1/(n+1)>0 whereas every output y_n is zero. The shared core still applies.
example : (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential
    (fun u : ℝ => extendedIndicator ({0}:Set ℝ) u+(u:EReal)) 0 := by
  have hf : is_l_smooth_on (fun u : ℝ => u) univ 0 := by
    rw [is_l_smooth_on_iff]
    refine ⟨fun u _ => differentiableAt_id,?_⟩
    intro x _ y _
    simp
  apply hf.proximal_gradient_critical_of_tendsto_pair_ereal
    (x := fun n : ℕ => 1/((n:ℝ)+1)) (y := fun _ => (0:ℝ))
    (t := fun n : ℕ => (n:ℝ)+1) (m := 1) zero_lt_one
    (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
    tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    (isClosed_singleton.lowerSemicontinuous_extendedIndicator 0) ⟨0,by simp⟩
  intro n
  have he : (fun u : ℝ => (((n:ℝ)+1 : ℝ):EReal)*extendedIndicator ({0}:Set ℝ) u) =
      extendedIndicator ({0}:Set ℝ) := by
    funext u
    by_cases hu : u ∈ ({0}:Set ℝ)
    · simp [extendedIndicator_of_mem hu]
    · simp only [extendedIndicator_of_not_mem hu]
      simpa only [EReal.coe_add, EReal.coe_one] using EReal.mul_top_of_pos
        (EReal.coe_pos.mpr (by positivity : (0:ℝ)<(n:ℝ)+1))
  rw [he,prox_extendedIndicator_eq_projection_mapping _ (by simp)]
  rw [mem_projection_mapping_iff]
  refine ⟨by simp,?_⟩
  rw [isMinOn_iff]
  intro y hy
  have hy0 : y = 0 := by simpa only [mem_singleton_iff] using hy
  subst y
  exact le_rfl
end OptlibRecovery.ERealCluster
