import experiment.«optlib-merge».tests.Polish028Recovery
import ReasLib.Optimization.Algorithms.BCD.Convergence
import «experiment».«optlib-merge».tests.BCDConvergenceRecovery
noncomputable section
open Set Filter Topology
namespace OptlibRecovery.BCDPublic
open BCDScheme
variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {l : NNReal}
variable {x0 : E} {y0 : F} (alg : BCDScheme.BCD f g H l x0 y0)
/- Preserve both original updates, including the new first coordinate in block two. -/
omit [ProperSpace E] [ProperSpace F] in
theorem isOrbit : _root_.BCD.IsOrbit f g H alg.c alg.d alg.z := by
  constructor
  · intro k
    exact (ProxViews.prox_prop_iff _ _ _).mp (alg.s₁ k)
  · intro k
    exact (ProxViews.prox_prop_iff _ _ _).mp (alg.s₂ k)
omit [ProperSpace E] [ProperSpace F] in
theorem objective_eq : alg.ψ = _root_.BCD.objective f g H := rfl
include alg in
private theorem step_valid (γ : ℝ) (hγ : 1 < γ) :
    0 < 1 / (γ * (l : ℝ)) ∧ 1 / (γ * (l : ℝ)) * l < 1 := by
  have hγpos : 0 < γ := by linarith
  constructor
  · exact div_pos zero_lt_one (mul_pos hγpos alg.lpos)
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (mul_pos hγpos alg.lpos)).mpr
    nlinarith [alg.lpos]
private theorem fixed_orbit (γ : ℝ)
    (hc : ∀ k, alg.c k = 1 / (γ * l)) (hd : ∀ k, alg.d k = 1 / (γ * l)) :
    _root_.BCD.IsOrbit f g H (fun _ => 1 / (γ * l)) (fun _ => 1 / (γ * l)) alg.z := by
  simpa only [funext hc, funext hd] using isOrbit alg
private theorem canonical_kl (h : KL.KL_function alg.ψ) :
    ∀ p, innerProductLimitingSubdifferentialAt (_root_.BCD.objective f g H) p ≠ ∅ →
      HasKLAt (_root_.BCD.objective f g H)
        (fun q => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt (_root_.BCD.objective f g H) q)) p := by
  intro p hp
  apply (KL.KL_point_iff_hasKLAt _ _).mp
  apply h p
  simpa only [Frechet.active_domain, Set.mem_setOf_eq, Frechet.subdifferential_eq] using hp
/- Original product-gradient interfaces, recovered through the general calculus module. -/
omit [ProperSpace E] [ProperSpace F] in
theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).fst = BCDScheme.grad_fst H z.snd z.fst := WithLp.gradient_fst_eq_slice h z
omit [ProperSpace E] [ProperSpace F] in
theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).snd = BCDScheme.grad_snd H z.fst z.snd := WithLp.gradient_snd_eq_slice h z
omit [ProperSpace E] [ProperSpace F] in
theorem lip_grad_fst (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun z : WithLp 2 (E × F) => BCDScheme.grad_fst H z.snd z.fst) :=
  WithLp.lipschitzWith_gradient_fst_slice h hl
omit [ProperSpace E] [ProperSpace F] in
theorem lip_grad_snd (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun z : WithLp 2 (E × F) => BCDScheme.grad_snd H z.fst z.snd) :=
  WithLp.lipschitzWith_gradient_snd_slice h hl
/- Original OPTLIB-0261, derived through the new public finite-length API. -/
theorem limited_length (γ : ℝ) (hγ : γ > 1)
    (hc : ∀ k, alg.c k = 1 / (γ * l)) (hd : ∀ k, alg.d k = 1 / (γ * l))
    (hb : Bornology.IsBounded (alg.z '' univ)) (hKL : KL.KL_function alg.ψ)
    (hlower : BddBelow (alg.ψ '' univ)) :
    ∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range n, ‖alg.z (k+1)-alg.z k‖ ≤ M := by
  have hs := OptlibRecovery.Polish028.old_bcd_summable_steps (fixed_orbit alg γ hc hd) alg.hf alg.hg alg.Hdiff alg.lip
    (step_valid alg γ hγ).1 (step_valid alg γ hγ).2
    (by simpa only [image_univ] using hb) (canonical_kl alg hKL)
    (by simpa only [objective_eq, image_univ] using hlower)
  exact ⟨∑' k, ‖alg.z (k+1)-alg.z k‖, fun n => hs.sum_le_tsum _ (fun _ _ => norm_nonneg _)⟩
/- Original OPTLIB-0262, with the original criticality representation restored. -/
theorem convergence_to_critpt (γ : ℝ) (hγ : γ > 1)
    (hc : ∀ k, alg.c k = 1 / (γ * l)) (hd : ∀ k, alg.d k = 1 / (γ * l))
    (hb : Bornology.IsBounded (alg.z '' univ)) (hKL : KL.KL_function alg.ψ)
    (hlower : BddBelow (alg.ψ '' univ)) :
    ∃ p : WithLp 2 (E × F), p ∈ Frechet.critial_point alg.ψ ∧
      Tendsto alg.z atTop (𝓝 p) := by
  obtain ⟨p,hconv,hcrit⟩ := OptlibRecovery.Polish028.old_bcd_tendsto_critical (fixed_orbit alg γ hc hd) alg.hf alg.hg
    alg.Hdiff alg.lip (step_valid alg γ hγ).1 (step_valid alg γ hγ).2
    (by simpa only [image_univ] using hb) (canonical_kl alg hKL)
    (by simpa only [objective_eq, image_univ] using hlower)
  exact ⟨p, by simpa only [Frechet.critial_point, mem_setOf_eq, Frechet.subdifferential_eq] using hcrit, hconv⟩
end OptlibRecovery.BCDPublic
