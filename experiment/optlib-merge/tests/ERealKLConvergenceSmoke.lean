import ReasLib.Optimization.Algorithms.ProximalGradient.Convergence
import Mathlib.Tactic
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.ERealKLConvergence
private lemma projection_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    (0:ℝ) ∈ P[({0,1}:Set ℝ)] x := by
  rw [mem_projection_mapping_iff]
  refine ⟨by simp,?_⟩
  rw [isMinOn_iff]
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact le_rfl
  · simp only [Real.norm_eq_abs,zero_sub,abs_neg,abs_of_nonpos hx]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-x)]
    linarith

private lemma two_point_kl (slope : ℝ → ENNReal) :
    HasKLAtEReal (fun u : ℝ => extendedIndicator ({0,1}:Set ℝ) u+(u:EReal)) slope 0 := by
  refine ⟨0,by simp,1,by norm_num,univ,univ_mem,fun r => r,?_,?_⟩
  · simpa only [one_mul] using IsKLDesingularizer.linear (by norm_num : 0 < (1:ℝ)) 1
  · intro y _ b hb hband
    change extendedIndicator ({0,1}:Set ℝ) y+(y:EReal) = (b:EReal) at hb
    by_cases hy : y ∈ ({0,1}:Set ℝ)
    · have he : y = b := EReal.coe_injective (by simpa only [extendedIndicator_of_mem hy,zero_add] using hb)
      subst b
      simp only [mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl | rfl <;> norm_num at hband
    · rw [extendedIndicator_of_not_mem hy,EReal.top_add_coe] at hb
      exact (EReal.coe_ne_top b hb.symm).elim

-- A genuinely changing nonconvex projected orbit: z0=1, then z_n=0 for n>0.
-- Positive steps alternate 2,1; the forward centres continue oscillating.
example : let z : ℕ → ℝ := fun n => if n=0 then 1 else 0
    let F : ℝ → EReal := fun u => extendedIndicator ({0,1}:Set ℝ) u+(u:EReal)
    Summable (fun n => ‖z (n+1)-z n‖) ∧ Tendsto z atTop (𝓝 0) ∧
      Tendsto (fun n => F (z n)) atTop (𝓝 (F 0)) ∧
      (0 : StrongDual ℝ ℝ) ∈ strongLimitingSubdifferential F 0 := by
  dsimp only
  let z : ℕ → ℝ := fun n => if n=0 then 1 else 0
  let t : ℕ → ℝ := fun n => if Even n then 2 else 1
  have ht (n : ℕ) : 1 ≤ t n := by dsimp [t];split_ifs <;> norm_num
  have hupper (n : ℕ) : t n ≤ 2 := by dsimp [t];split_ifs <;> norm_num
  have hf : is_l_smooth_on (fun u : ℝ => u) univ 0 := by
    rw [is_l_smooth_on_iff]
    refine ⟨fun u _ => differentiableAt_id,?_⟩
    intro x _ y _
    simp
  have hzC (n : ℕ) : z n ∈ ({0,1}:Set ℝ) := by dsimp [z];split_ifs <;> simp
  have hcompact : IsCompact (closure (range z)) :=
    ((Set.finite_singleton (1:ℝ)).insert 0).isCompact.of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨n,rfl⟩;exact hzC n)
        ((Set.finite_singleton (1:ℝ)).insert 0).isClosed)
  have heventual : z =ᶠ[atTop] fun _ => (0:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [z,show n ≠ 0 by omega]
  have hz : Tendsto z atTop (𝓝 0) := tendsto_const_nhds.congr' heventual.symm
  have hcluster (p : ℝ) (hc : MapClusterPt p atTop z) : p = 0 := by
    obtain ⟨α,hα,hp⟩ := hc.tendsto_subseq
    exact tendsto_nhds_unique hp (hz.comp hα.tendsto_atTop)
  have hg (p : ℝ) (_ : MapClusterPt p atTop z) : LowerSemicontinuousAt
      (extendedIndicator ({0,1}:Set ℝ)) p :=
    ((Set.finite_singleton (1:ℝ)).insert 0).isClosed.lowerSemicontinuous_extendedIndicator p
  have hKL (p : ℝ) (hc : MapClusterPt p atTop z) : HasKLAtEReal
      (fun u : ℝ => extendedIndicator ({0,1}:Set ℝ) u+(u:EReal))
      (fun u => Metric.infEDist 0 (strongLimitingSubdifferential
        (fun v : ℝ => extendedIndicator ({0,1}:Set ℝ) v+(v:EReal)) u)) p := by
    rw [hcluster p hc]
    exact two_point_kl _
  have hi : ∃ r : ℝ, extendedIndicator ({0,1}:Set ℝ) (z 0) = (r:EReal) :=
    ⟨0,by simp [extendedIndicator_of_mem (hzC 0)]⟩
  have hb (n : ℕ) : (0:EReal) ≤ extendedIndicator ({0,1}:Set ℝ) (z n)+(z n:EReal) := by
    have hn : (0:ℝ) ≤ z n := by dsimp [z];split_ifs <;> norm_num
    simpa only [extendedIndicator_of_mem (hzC n),zero_add,EReal.coe_zero] using EReal.coe_le_coe hn
  have hp (n : ℕ) : z (n+1) ∈ prox[fun u => (t n:EReal)*extendedIndicator ({0,1}:Set ℝ) u]
      (z n-t n • gradient (fun u : ℝ => u) (z n)) := by
    have hpos : 0 < t n := lt_of_lt_of_le zero_lt_one (ht n)
    have he : (fun u => (t n:EReal)*extendedIndicator ({0,1}:Set ℝ) u) =
        extendedIndicator ({0,1}:Set ℝ) := by
      funext u
      by_cases hu : u ∈ ({0,1}:Set ℝ)
      · simp [extendedIndicator_of_mem hu]
      · simp [extendedIndicator_of_not_mem hu,EReal.mul_top_of_pos (EReal.coe_pos.mpr hpos)]
    rw [he,prox_extendedIndicator_eq_projection_mapping _ (by simp)]
    have hnext : z (n+1) = 0 := by simp [z]
    rw [hnext]
    apply projection_zero_of_nonpos
    simp only [gradient_eq_deriv',deriv_id'',smul_eq_mul,mul_one]
    by_cases hn : n=0
    · subst n;norm_num [z,t]
    · simp only [z,if_neg hn,zero_sub]
      linarith
  have hs := hf.proximal_gradient_summable_steps_kl_ereal
    (m := 1) (T := 2) (A := 0) zero_lt_one ht hupper (by norm_num)
    hi hb hcompact hg hKL hp
  obtain ⟨p,hconv,hvalue,hcrit⟩ := hf.proximal_gradient_tendsto_critical_kl_ereal
    (m := 1) (T := 2) (A := 0) zero_lt_one ht hupper (by norm_num)
    hi hb hcompact hg hKL hp
  have hp0 : p=0 := tendsto_nhds_unique hconv hz
  subst p
  exact ⟨hs,hconv,hvalue,hcrit⟩
end OptlibRecovery.ERealKLConvergence
