import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
-- Shrinking steps are allowed in square summability; no positive lower bound.
example {f : E → ℝ} {g : E → EReal} {L : NNReal} {z : ℕ → E} {A : ℝ}
    (hf : is_l_smooth_on f univ L) (hL : (L:ℝ) < 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal))
    (hlower : ∀ n, (A:EReal) ≤ g (z n)+(f (z n):EReal))
    (hp : ∀ (n : ℕ), z (n+1) ∈ prox[fun u => ((1/((n:ℝ)+1):ℝ):EReal)*g u]
      (z n-(1/((n:ℝ)+1)) • gradient f (z n))) :
    Summable (fun n => ‖z (n+1)-z n‖^2) := by
  apply hf.proximal_gradient_summable_step_squares_ereal (T := 1)
    (fun n => by positivity) ?_ (by simpa using hL) hinit hlower hp
  intro n
  apply (div_le_one (by positivity : (0:ℝ)<(n:ℝ)+1)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

-- Closed, possibly nonconvex constraints; no displacement limit is a premise.
theorem projected_cluster_of_energy_bound {f : E → ℝ} {C : Set E} {L : NNReal}
    {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m T A : ℝ}
    (hf : is_l_smooth_on f univ L) (hC : IsClosed C)
    (hm : 0 < m) (ht : ∀ n, m ≤ t n) (hupper : ∀ n, t n ≤ T)
    (hsmall : T*(L:ℝ)<1) (hinit : z 0 ∈ C) (hlower : ∀ n, A ≤ f (z n))
    (hc : MapClusterPt p atTop z)
    (hp : ∀ n, z (n+1) ∈ P[C] (z n-t n • gradient f (z n))) :
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => extendedIndicator C u+(f u:EReal)) p := by
  have hzC (n : ℕ) : z n ∈ C := by
    cases n with
    | zero => exact hinit
    | succ n => exact (mem_projection_mapping_iff.mp (hp n)).1
  have hpC : p ∈ C := hC.mem_of_mapClusterPt hc (Eventually.of_forall hzC)
  refine hf.proximal_gradient_critical_of_mapClusterPt_of_descent_ereal (A := A) hm ht hupper hsmall
    ⟨0,by simp [extendedIndicator_of_mem hinit]⟩ ?_ hc
    (hC.lowerSemicontinuous_extendedIndicator p) ⟨0,by simp [extendedIndicator_of_mem hpC]⟩ ?_
  · intro n
    simpa [extendedIndicator_of_mem (hzC n)] using EReal.coe_le_coe (hlower n)
  · intro n
    have he : (fun u => (t n:EReal)*extendedIndicator C u) = extendedIndicator C := by
      funext u
      by_cases hu : u ∈ C
      · simp [extendedIndicator_of_mem hu]
      · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos
          (EReal.coe_pos.mpr (lt_of_lt_of_le hm (ht n)))]
    rw [he,prox_extendedIndicator_eq_projection_mapping C ⟨p,hpC⟩]
    exact hp n

-- Actual two-point nonconvex constraint and positive, alternating steps 1,2.
-- The orbit is zero while its forward centres alternate between -1 and -2.
example : (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential
    (fun u : ℝ => extendedIndicator ({0,1}:Set ℝ) u+(u:EReal)) 0 := by
  have hf : is_l_smooth_on (fun u : ℝ => u) univ 0 := by
    rw [is_l_smooth_on_iff]
    refine ⟨fun u _ => differentiableAt_id,?_⟩
    intro x _ y _
    simp
  apply projected_cluster_of_energy_bound (z := fun _ => (0:ℝ))
    (t := fun n => if Even n then (1:ℝ) else 2) (m := 1) (T := 2) (A := 0)
    hf (by exact ((Set.finite_singleton (1:ℝ)).insert 0).isClosed)
    zero_lt_one (fun n => by dsimp; split_ifs <;> norm_num)
    (fun n => by dsimp; split_ifs <;> norm_num) (by norm_num) (by simp)
    (fun _ => le_rfl) tendsto_const_nhds.mapClusterPt
  intro n
  rw [mem_projection_mapping_iff]
  refine ⟨by simp,?_⟩
  rw [isMinOn_iff]
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact le_rfl
  · simp only [gradient_eq_deriv',deriv_id'',smul_eq_mul,mul_one,zero_sub,sub_neg_eq_add,zero_add]
    split_ifs <;> norm_num
end OptlibRecovery.ERealDescent
