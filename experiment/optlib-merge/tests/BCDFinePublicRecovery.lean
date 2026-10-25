import experiment.«optlib-merge».tests.Polish028Recovery
import ReasLib.Optimization.Algorithms.BCD.Convergence
import «experiment».«optlib-merge».tests.BCDPublicRecovery
noncomputable section
open Set Filter Topology Bornology
namespace OptlibRecovery.BCDFinePublic
open BCDScheme
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ}
variable {x0 : E} {y0 : F} {l : NNReal} {alg : BCDScheme.BCD f g H l x0 y0}
include alg in
private theorem step_valid (γ : ℝ) (hγ : 1 < γ) :
    0 < 1/(γ*(l:ℝ)) ∧ 1/(γ*(l:ℝ))*l < 1 := by
  have hg : 0 < γ := by linarith
  constructor
  · exact div_pos zero_lt_one (mul_pos hg alg.lpos)
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (mul_pos hg alg.lpos)).mpr
    nlinarith [alg.lpos]
private theorem fixed_orbit (γ : ℝ)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l)) :
    _root_.BCD.IsOrbit f g H (fun _ => 1/(γ*l)) (fun _ => 1/(γ*l)) alg.z := by
  simpa only [funext ck,funext dk] using BCDPublic.isOrbit alg

theorem Sufficient_Descent1 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l)) :
    ∃ ρ₁ > 0, ρ₁ = (γ-1)*l ∧ ∀ k, ρ₁/2*‖alg.z (k+1)-alg.z k‖^2 ≤
      alg.ψ (alg.z k)-alg.ψ (alg.z (k+1)) := by
  refine ⟨(γ-1)*l,mul_pos (by linarith) alg.lpos,rfl,?_⟩
  intro k
  have h := (fixed_orbit γ ck dk).descent_with_coefficient alg.Hdiff alg.lip
    (step_valid (alg:=alg) γ hγ).1 k
  have he : (1/(1/(γ*(l:ℝ)))-(l:ℝ))/2 = ((γ-1)*(l:ℝ))/2 := by
    rw [one_div_one_div]
    ring
  simpa only [he,BCDPublic.objective_eq alg] using h

theorem Sufficient_Descent2 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l)) :
    ∀ k, alg.ψ (alg.z (k+1)) ≤ alg.ψ (alg.z k) := by
  obtain ⟨r,hr,_,hs⟩ := Sufficient_Descent1 γ hγ ck dk
  intro k
  have hn : 0 ≤ r/2*‖alg.z (k+1)-alg.z k‖^2 := by positivity
  linarith [hs k]
private theorem vanishing_steps (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (hlower : BddBelow (alg.ψ '' univ)) :
    Tendsto (fun k => ‖alg.z (k+1)-alg.z k‖) atTop (𝓝 0) := by
  have hs := OptlibRecovery.Polish028.old_bcd_summable_step_squares (fixed_orbit γ ck dk) alg.Hdiff alg.lip
    (step_valid (alg:=alg) γ hγ).1 (step_valid (alg:=alg) γ hγ).2
    (by simpa only [BCDPublic.objective_eq alg,image_univ] using hlower)
  simpa using hs.tendsto_atTop_zero.sqrt

variable [properE : ProperSpace E] [properF : ProperSpace F]
include properE properF in
theorem fconv (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (α : ℕ → ℕ) (p : WithLp 2 (E × F)) (hα : StrictMono α)
    (hconv : Tendsto (fun n => alg.z (α n)) atTop (𝓝 p))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hlower : BddBelow (alg.ψ '' univ)) :
    Tendsto (fun n => f (alg.z (α n)).fst) atTop (𝓝 (f p.fst)) := by
  exact ((fixed_orbit γ ck dk).tendsto_values_subseq alg.Hdiff alg.lip
    (step_valid (alg:=alg) γ hγ).1 (alg.hf _) (alg.hg _)
    (vanishing_steps γ hγ ck dk hlower) hα hconv).1
include properE properF in
theorem gconv (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (α : ℕ → ℕ) (p : WithLp 2 (E × F)) (hα : StrictMono α)
    (hconv : Tendsto (fun n => alg.z (α n)) atTop (𝓝 p))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hlower : BddBelow (alg.ψ '' univ)) :
    Tendsto (fun n => g (alg.z (α n)).snd) atTop (𝓝 (g p.snd)) := by
  exact ((fixed_orbit γ ck dk).tendsto_values_subseq alg.Hdiff alg.lip
    (step_valid (alg:=alg) γ hγ).1 (alg.hf _) (alg.hg _)
    (vanishing_steps γ hγ ck dk hlower) hα hconv).2.1
include properE properF in
theorem psiconv (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (α : ℕ → ℕ) (p : WithLp 2 (E × F)) (hα : StrictMono α)
    (hconv : Tendsto (fun n => alg.z (α n)) atTop (𝓝 p))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hlower : BddBelow (alg.ψ '' univ)) :
    Tendsto (fun n => alg.ψ (alg.z (α n))) atTop (𝓝 (alg.ψ p)) := by
  simpa only [BCDPublic.objective_eq alg] using
    ((fixed_orbit γ ck dk).tendsto_values_subseq alg.Hdiff alg.lip
      (step_valid (alg:=alg) γ hγ).1 (alg.hf _) (alg.hg _)
      (vanishing_steps γ hγ ck dk hlower) hα hconv).2.2
include properE properF in
theorem limitset_property_1 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hlower : BddBelow (alg.ψ '' univ)) :
    (BCDConvergence.limit_set alg.z).Nonempty ∧
      BCDConvergence.limit_set alg.z ⊆ Frechet.critial_point alg.ψ := by
  letI : ProperSpace (WithLp 2 (E × F)) :=
    (WithLp.prod_antilipschitzWith_toLp 2 E F).properSpace
      (WithLp.prod_continuous_toLp 2 E F) (WithLp.toLp_surjective 2)
  constructor
  · obtain ⟨p,_,hp⟩ := bd.isCompact_closure.exists_mapClusterPt_of_frequently
      (l:=atTop) (f:=alg.z) (Frequently.of_forall
        (fun n => subset_closure (mem_image_of_mem alg.z (mem_univ n))))
    exact ⟨p,hp⟩
  · intro p hp
    have h := (fixed_orbit γ ck dk).isCritical_of_mapClusterPt alg.Hdiff alg.lip
      (step_valid (alg:=alg) γ hγ).1
      (alg.hf _) (alg.hg _) (vanishing_steps γ hγ ck dk hlower) hp
    simpa only [Frechet.critial_point,mem_setOf_eq,Frechet.subdifferential_eq,
      BCDPublic.objective_eq alg] using h
include properE properF in
theorem limitset_property_4 (γ : ℝ) (hγ : γ > 1)
    (ck : ∀ k, alg.c k = 1/(γ*l)) (dk : ∀ k, alg.d k = 1/(γ*l))
    (bd : Bornology.IsBounded (alg.z '' univ)) (hlower : BddBelow (alg.ψ '' univ)) :
    ∃ c : ℝ, ∀ p ∈ BCDConvergence.limit_set alg.z, alg.ψ p = c := by
  have hmono : Antitone (alg.ψ ∘ alg.z) := antitone_nat_of_succ_le (Sufficient_Descent2 γ hγ ck dk)
  have hb : BddBelow (range (alg.ψ ∘ alg.z)) := by
    apply hlower.mono
    rintro _ ⟨n,rfl⟩
    exact mem_image_of_mem alg.ψ (mem_univ (alg.z n))
  have ht := tendsto_atTop_ciInf hmono hb
  refine ⟨⨅ n : ℕ, alg.ψ (alg.z n),fun p hp => ?_⟩
  obtain ⟨α,hα,hconv⟩ := MapClusterPt.tendsto_subseq hp
  exact tendsto_nhds_unique (psiconv γ hγ ck dk α p hα hconv bd hlower)
    (ht.comp hα.tendsto_atTop)
end OptlibRecovery.BCDFinePublic
