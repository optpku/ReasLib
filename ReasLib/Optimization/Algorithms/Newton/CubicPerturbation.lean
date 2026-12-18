/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicStability
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Combination
public import ReasLib.Analysis.Convex.Hessian.Operator
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stability of a cubic step under changes of the objective and base point
-/

@[expose] public section

noncomputable section

namespace CubicComparison

open Filter HasLipschitzContinuousHessian
open scoped Gradient RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} {l : Filter ι} {f g : E → ℝ} {F : ι → E → ℝ} {x : ι → E} {y : E}

/-- Convergence along changing base points. The Hessian assumption is
pointwise on vectors and need not be convergence in the operator norm. -/
structure JetConvergence (F : ι → E → ℝ) (l : Filter ι) (f : E → ℝ) : Prop where
  value : ∀ {x : ι → E} {y : E}, Tendsto x l (𝓝 y) →
    Tendsto (fun i => F i (x i)) l (𝓝 (f y))
  grad : ∀ {x : ι → E} {y : E}, Tendsto x l (𝓝 y) →
    Tendsto (fun i => ∇ (F i) (x i)) l (𝓝 (∇ f y))
  quadratic : ∀ {x : ι → E} {y : E}, Tendsto x l (𝓝 y) → ∀ u,
    Tendsto (fun i => hessian (F i) (x i) u) l (𝓝 (hessian f y u))

theorem JetConvergence.step (h : JetConvergence F l f)
    {ρ : ℝ} (hr : 0 < ρ) (hc : ∀ i, ConvexOn ℝ Set.univ (F i))
    (hd : ∀ i, ContDiff ℝ 2 (F i)) (hx : Tendsto x l (𝓝 y))
    {p : ι → E} {q : E}
    (hp : ∀ i, force (hessian (F i) (x i)) ρ (x i-p i) = ∇ (F i) (x i))
    (hq : force (hessian f y) ρ (y-q) = ∇ f y) :
    Tendsto p l (𝓝 q) := by
  have he : Tendsto (fun i => x i-p i) l (𝓝 (y-q)) := by
    refine tendsto_of_residual (A:=fun i => hessian (F i) (x i)) ?_ hr ?_
    · exact Eventually.of_forall fun i =>
        (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
          (hd i).contDiffOn).mp (hc i) _ (Set.mem_univ _)
    have h₁ := (h.quadratic hx (y-q)).add_const ((ρ*‖y-q‖) • (y-q))
    have h₂ := (h.grad hx).sub h₁
    rw [← hq,force,sub_self] at h₂
    simp only [hp]
    exact h₂
  simpa only [sub_sub_cancel] using hx.sub he

/-- Convex combinations tend to the first objective as the second weight vanishes. -/
theorem jetConvergence_combination {L K : NNReal} {a : ι → ℝ}
    (hf : f ∈ C22[L]) (hg : g ∈ C22[K]) (ha : Tendsto a l (𝓝 0)) :
    JetConvergence (fun i x => (1-a i)*f x+a i*g x) l f := by
  have hc : Tendsto (fun i => 1-a i) l (𝓝 1) := by simpa using ha.const_sub 1
  constructor
  · intro x y hx
    have h₁ := hf.contDiff.continuous.continuousAt.tendsto.comp hx
    have h₂ := hg.contDiff.continuous.continuousAt.tendsto.comp hx
    simpa only [one_mul,zero_mul,add_zero] using! (hc.mul h₁).add (ha.mul h₂)
  · intro x y hx
    have h₁ := (hf.contDiff.contDiffAt (x:=y)).differentiableAt_gradient_of_two.continuousAt
    have h₂ := (hg.contDiff.contDiffAt (x:=y)).differentiableAt_gradient_of_two.continuousAt
    simpa only [gradient_combination hf hg,one_smul,zero_smul,add_zero] using!
      (hc.smul (h₁.tendsto.comp hx)).add (ha.smul (h₂.tendsto.comp hx))
  intro x y hx u
  have h₁ := ((lipschitz hf).continuous.clm_apply (continuous_const (y:=u))).continuousAt (x:=y)
  have h₂ := ((lipschitz hg).continuous.clm_apply (continuous_const (y:=u))).continuousAt (x:=y)
  simpa only [hessian_combination hf hg,add_apply,smul_apply,one_smul,zero_smul,add_zero] using!
    (hc.smul (h₁.tendsto.comp hx)).add (ha.smul (h₂.tendsto.comp hx))

end CubicComparison
