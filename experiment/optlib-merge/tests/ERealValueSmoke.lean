import ReasLib.Optimization.Algorithms.ProximalGradient.ExtendedReal
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealValue
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
-- The non-strict boundary is permitted; no lower-step or LSC assumption occurs.
example {f : E → ℝ} {g : E → EReal} {z : ℕ → E} {A : ℝ}
    (hf : is_l_smooth_on f univ 1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal))
    (hlower : ∀ n, (A:EReal) ≤ g (z n)+(f (z n):EReal))
    (hp : ∀ n, z (n+1) ∈ prox[g] (z n-gradient f (z n))) :
    ∃ ℓ : ℝ, Tendsto (fun n => g (z n)+(f (z n):EReal)) atTop (𝓝 (ℓ:EReal)) := by
  apply hf.proximal_gradient_exists_value_limit_ereal (t := fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => by norm_num) hinit hlower
  simpa using hp

-- A single common value for all given finite LSC cluster points, without full
-- trajectory convergence or any assumed common cluster value.
theorem equal_cluster_values {f : E → ℝ} {g : E → EReal} {L : NNReal}
    {z : ℕ → E} {t : ℕ → ℝ} {p q : E} {m T A : ℝ}
    (hf : is_l_smooth_on f univ L) (hm : 0 < m) (ht : ∀ n, m ≤ t n)
    (hupper : ∀ n, t n ≤ T) (hsmall : T*(L:ℝ)<1)
    (hinit : ∃ r : ℝ, g (z 0) = (r:EReal))
    (hlower : ∀ n, (A:EReal) ≤ g (z n)+(f (z n):EReal))
    (hp : MapClusterPt p atTop z) (hq : MapClusterPt q atTop z)
    (hgp : LowerSemicontinuousAt g p) (hgq : LowerSemicontinuousAt g q)
    (hfp : ∃ r : ℝ, g p = (r:EReal)) (hfq : ∃ r : ℝ, g q = (r:EReal))
    (horbit : ∀ n, z (n+1) ∈ prox[fun u => (t n:EReal)*g u]
      (z n-t n • gradient f (z n))) :
    g p+(f p:EReal) = g q+(f q:EReal) :=
  tendsto_nhds_unique
    (hf.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal hm ht hupper hsmall
      hinit hlower hp hgp hfp horbit)
    (hf.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal hm ht hupper hsmall
      hinit hlower hq hgq hfq horbit)

-- Closed, possibly nonconvex constraints; both value matching and criticality.
theorem projected_cluster_value_and_critical {f : E → ℝ} {C : Set E} {L : NNReal}
    {z : ℕ → E} {t : ℕ → ℝ} {p : E} {m T A : ℝ}
    (hf : is_l_smooth_on f univ L) (hC : IsClosed C)
    (hm : 0 < m) (ht : ∀ n, m ≤ t n) (hupper : ∀ n, t n ≤ T)
    (hsmall : T*(L:ℝ)<1) (hinit : z 0 ∈ C) (hlower : ∀ n, A ≤ f (z n))
    (hc : MapClusterPt p atTop z)
    (hp : ∀ n, z (n+1) ∈ P[C] (z n-t n • gradient f (z n))) :
    Tendsto (fun n => extendedIndicator C (z n)+(f (z n):EReal)) atTop
      (𝓝 (extendedIndicator C p+(f p:EReal))) ∧
    (0 : StrongDual ℝ E) ∈ strongLimitingSubdifferential
      (fun u => extendedIndicator C u+(f u:EReal)) p := by
  have hzC (n : ℕ) : z n ∈ C := by
    cases n with
    | zero => exact hinit
    | succ n => exact (mem_projection_mapping_iff.mp (hp n)).1
  have hpC : p ∈ C := hC.mem_of_mapClusterPt hc (Eventually.of_forall hzC)
  have hi : ∃ r : ℝ, extendedIndicator C (z 0) = (r:EReal) :=
    ⟨0,by simp [extendedIndicator_of_mem hinit]⟩
  have hb (n : ℕ) : (A:EReal) ≤ extendedIndicator C (z n)+(f (z n):EReal) := by
    simpa [extendedIndicator_of_mem (hzC n)] using EReal.coe_le_coe (hlower n)
  have hfin : ∃ r : ℝ, extendedIndicator C p = (r:EReal) :=
    ⟨0,by simp [extendedIndicator_of_mem hpC]⟩
  have hprox (n : ℕ) : z (n+1) ∈ prox[fun u => (t n:EReal)*extendedIndicator C u]
      (z n-t n • gradient f (z n)) := by
    have he : (fun u => (t n:EReal)*extendedIndicator C u) = extendedIndicator C := by
      funext u
      by_cases hu : u ∈ C
      · simp [extendedIndicator_of_mem hu]
      · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos
          (EReal.coe_pos.mpr (lt_of_lt_of_le hm (ht n)))]
    rw [he,prox_extendedIndicator_eq_projection_mapping C ⟨p,hpC⟩]
    exact hp n
  exact ⟨hf.proximal_gradient_tendsto_value_of_mapClusterPt_of_descent_ereal
    hm ht hupper hsmall hi hb hc (hC.lowerSemicontinuous_extendedIndicator p) hfin hprox,
    hf.proximal_gradient_critical_of_mapClusterPt_of_descent_ereal
    hm ht hupper hsmall hi hb hc (hC.lowerSemicontinuous_extendedIndicator p) hfin hprox⟩
-- Actual two-point nonconvex constraint and positive, alternating steps 1,2.
-- The orbit is zero while its forward centres alternate between -1 and -2.
example : Tendsto (fun _ : ℕ => extendedIndicator ({0,1}:Set ℝ) 0+(0:EReal)) atTop
      (𝓝 (extendedIndicator ({0,1}:Set ℝ) 0+(0:EReal))) ∧
    (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential
    (fun u : ℝ => extendedIndicator ({0,1}:Set ℝ) u+(u:EReal)) 0 := by
  have hf : is_l_smooth_on (fun u : ℝ => u) univ 0 := by
    rw [is_l_smooth_on_iff]
    refine ⟨fun u _ => differentiableAt_id,?_⟩
    intro x _ y _
    simp
  apply projected_cluster_value_and_critical (z := fun _ => (0:ℝ))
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
end OptlibRecovery.ERealValue

namespace OptlibRecovery.ERealValue
-- At tL=1 arbitrary trajectories can be proximal orbits with constant energy.
-- This validates the energy theorem's boundary without promising vanishing steps.
theorem boundary_any_orbit (z : ℕ → ℝ) :
    (∀ n, z (n+1) ∈ prox[fun u : ℝ => ((-(u^2/2):ℝ):EReal)]
      (z n-gradient (fun u : ℝ => u^2/2) (z n))) ∧
    ∃ ℓ : ℝ, Tendsto (fun n => ((-((z n)^2/2):ℝ):EReal)+(((z n)^2/2:ℝ):EReal))
      atTop (𝓝 (ℓ:EReal)) := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => u^2/2) x x := by
    convert ((hasDerivAt_id x).pow 2).div_const 2 using 1; simp only [id_eq]; ring
  have hgrad (x : ℝ) : gradient (fun u : ℝ => u^2/2) x = x := by
    rw [gradient_eq_deriv',(hd x).deriv]
  have hf : is_l_smooth_on (fun u : ℝ => u^2/2) univ 1 := by
    rw [is_l_smooth_on_iff_forall_norm_sub_le]
    refine ⟨fun u _ => (hd u).differentiableAt,?_⟩
    intro x _ y _
    simp [hgrad]
  have hobj (u : ℝ) : proximal_objective (fun v : ℝ => ((-(v^2/2):ℝ):EReal)) 0 u = 0 := by
    simp only [proximal_objective_apply,sub_zero,Real.norm_eq_abs,sq_abs,←EReal.coe_add]
    convert EReal.coe_zero using 1; congr 1; ring
  have hp (n : ℕ) : z (n+1) ∈ prox[fun u : ℝ => ((-(u^2/2):ℝ):EReal)]
      (z n-gradient (fun u : ℝ => u^2/2) (z n)) := by
    rw [hgrad,sub_self,mem_proximal_mapping_iff,isMinOn_univ_iff]
    intro u
    simp only [hobj,le_refl]
  refine ⟨hp,?_⟩
  refine hf.proximal_gradient_exists_value_limit_ereal (g := fun u : ℝ => ((-(u^2/2):ℝ):EReal)) (z := z)
    (t := fun _ => 1) (A := 0)
    (fun _ => zero_lt_one) (fun _ => by norm_num) ⟨-((z 0)^2/2),rfl⟩ ?_ ?_
  · intro n
    simp only [←EReal.coe_add,neg_add_cancel,EReal.coe_zero,le_refl]
  · simpa only [EReal.coe_one,one_mul,one_smul] using hp
end OptlibRecovery.ERealValue
