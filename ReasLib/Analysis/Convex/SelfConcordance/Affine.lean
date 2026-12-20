/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Analysis.Calculus.FDeriv.Affine
import ReasLib.Analysis.Calculus.LineDeriv.Iterated
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Affine operations on self-concordant functions

Precomposition with a continuous affine map preserves the
self-concordance constant on the preimage of the domain. It also
preserves the parameter of a self-concordant barrier. Adding a
real-valued affine term preserves self-concordance because the second
and third directional derivatives are unchanged.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 5.
-/

public section

namespace ConvexAnalysis.IsSelfConcordantOnWith

universe u v

variable {E : Type u} {E₁ : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Precomposing an objective that is self-concordant on `dom` with a continuous affine map
`g` gives a self-concordant objective on `g ⁻¹' dom` with the same constant `Mf`. -/
theorem comp_continuousAffineMap
    {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (g : E →ᴬ[ℝ] E₁) :
    IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g) := by
  have hopen : IsOpen (g ⁻¹' dom) := hf.isOpen_domain.preimage g.continuous
  have hsmooth : ContDiffOn ℝ 3 (f ∘ g) (g ⁻¹' dom) :=
    hf.contDiffOn.comp g.contDiff.contDiffOn (fun _ hx ↦ hx)
  refine ⟨hopen, hsmooth, hf.convexOn.comp_affineMap (g : E →ᵃ[ℝ] E₁), ?_⟩
  intro x hx u
  have hx_dom : g x ∈ dom := hx
  have hcont : ContDiffAt ℝ 2 f (g x) :=
    (hf.contDiffOn.contDiffAt (hf.isOpen_domain.mem_nhds hx_dom)).of_le (by norm_num)
  have hpull :
      thirdDirectionalDerivative (f ∘ g) x u = ReasLib.thirdDirectionalFDeriv (f ∘ g) x u :=
    thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hopen hsmooth hx
  have himage :
      thirdDirectionalDerivative f (g x) (g.contLinear u) =
        ReasLib.thirdDirectionalFDeriv f (g x) (g.contLinear u) :=
    thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hf.isOpen_domain hf.contDiffOn hx_dom
  rw [← hpull, thirdDirectionalDerivative_comp_affine, himage,
    hessianLocalNorm_comp_affine f g x u hcont]
  exact hf.third_deriv_bound hx_dom (g.contLinear u)

/-- Precomposing a self-concordant objective with an affine map `g` from a finite-dimensional
space preserves its self-concordance constant `Mf` on the preimage `g ⁻¹' dom`. -/
theorem comp_affineMap
    [FiniteDimensional ℝ E]
    {dom : Set E₁} {Mf : NNReal} {f : E₁ → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (g : E →ᵃ[ℝ] E₁) :
    IsSelfConcordantOnWith (g ⁻¹' dom) Mf (f ∘ g) :=
  hf.comp_continuousAffineMap ⟨g, g.continuous_of_finiteDimensional⟩

/-- Adding a real-valued continuous affine map to a self-concordant function preserves its
domain and self-concordance constant. The second and third derivatives along each line are
unchanged. -/
theorem add_continuousAffineMap
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (g : E →ᴬ[ℝ] ℝ) :
    IsSelfConcordantOnWith dom Mf (fun x ↦ f x + g x) := by
  have hsmooth : ContDiffOn ℝ 3 (fun x ↦ f x + g x) dom :=
    hf.contDiffOn.add g.contDiff.contDiffOn
  have hgconv : ConvexOn ℝ dom g := by
    have hg : ConvexOn ℝ Set.univ g := by
      simpa using (convexOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).comp_affineMap
        (g : E →ᵃ[ℝ] ℝ)
    exact hg.subset (Set.subset_univ _) hf.convexOn.1
  refine ⟨hf.isOpen_domain, hsmooth, hf.convexOn.add hgconv, ?_⟩
  intro x hx u
  have hfx : ContDiffAt ℝ 3 f x := hf.contDiffOn.contDiffAt (hf.isOpen_domain.mem_nhds hx)
  have hline : ContDiffAt ℝ 3 (fun t : ℝ ↦ x + t • u) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hslice : ContDiffAt ℝ 3 (directionalSlice f x u) 0 := by
    have hfx₀ : ContDiffAt ℝ 3 f (x + (0 : ℝ) • u) := by simpa using hfx
    exact hfx₀.comp 0 hline
  have hgline : directionalSlice g x u = fun t : ℝ ↦ g x + t * g.contLinear u := by
    funext t
    simp only [directionalSlice_apply, add_comm x, ← vadd_eq_add, g.map_vadd, map_smul]
    simp [smul_eq_mul, add_comm]
  have hgslice : ContDiffAt ℝ 3 (directionalSlice g x u) 0 := by
    rw [hgline]
    exact contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)
  have hsum : directionalSlice (fun y ↦ f y + g y) x u =
      directionalSlice f x u + directionalSlice g x u := rfl
  have hderiv (n : ℕ) (hn : 2 ≤ n) (hn3 : (n : WithTop ℕ∞) ≤ 3) :
      iteratedDeriv n (directionalSlice (fun y ↦ f y + g y) x u) 0 =
        iteratedDeriv n (directionalSlice f x u) 0 := by
    rw [hsum, iteratedDeriv_add (hslice.of_le hn3) (hgslice.of_le hn3), hgline,
      iteratedDeriv_const_add (by omega) (g x), iteratedDeriv_mul_const_field (fun t : ℝ ↦ t),
      iteratedDeriv_fun_id]
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega]
  have hnorm :
      hessianLocalNorm (fun y ↦ f y + g y) x u = hessianLocalNorm f x u := by
    rw [hessianLocalNorm_def, hessianLocalNorm_def,
      ← secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem hf.isOpen_domain hsmooth hx,
      ← secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem hf.isOpen_domain hf.contDiffOn hx]
    exact congrArg Real.sqrt (hderiv 2 (by decide) (by norm_num))
  change |iteratedFDeriv ℝ 3 (fun y ↦ f y + g y) x (fun _ ↦ u)| ≤ _
  rw [← thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hf.isOpen_domain hsmooth hx,
    show thirdDirectionalDerivative (fun y ↦ f y + g y) x u =
      thirdDirectionalDerivative f x u from hderiv 3 (by decide) (by norm_num),
    thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hf.isOpen_domain hf.contDiffOn hx, hnorm]
  exact hf.third_deriv_bound hx u

/-- If `f` is self-concordant on `dom` with constant `Mf`, adding the linear term
`x ↦ inner ℝ c x` preserves self-concordance on the same domain with the same constant. -/
theorem add_inner
    {dom : Set E} {Mf : NNReal} {f : E → ℝ}
    (hf : IsSelfConcordantOnWith dom Mf f) (c : E) :
    IsSelfConcordantOnWith dom Mf (fun x ↦ inner ℝ c x + f x) := by
  let g := (InnerProductSpace.toDual ℝ E c).toContinuousAffineMap
  have hsum : (fun x ↦ f x + g x) = (fun x ↦ inner ℝ c x + f x) := by
    funext x
    simpa only [g, ContinuousLinearMap.coe_toContinuousAffineMap,
      InnerProductSpace.toDual_apply_apply] using add_comm (f x) (inner ℝ c x)
  rw [← hsum]
  exact hf.add_continuousAffineMap g

end ConvexAnalysis.IsSelfConcordantOnWith

namespace ConvexAnalysis.IsSelfConcordantBarrierOnWith

open scoped Gradient

variable {E : Type u} {E₁ : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Precomposing a `ν`-self-concordant barrier `F` on `dom` with a continuous affine map `g`
gives a `ν`-self-concordant barrier on the affine preimage `g ⁻¹' dom`. -/
theorem comp_continuousAffineMap
    {dom : Set E₁} {ν : NNReal} {F : E₁ → ℝ}
    (h : IsSelfConcordantBarrierOnWith dom ν F) (g : E →ᴬ[ℝ] E₁) :
    IsSelfConcordantBarrierOnWith (g ⁻¹' dom) ν (F ∘ g) := by
  have hstd := h.toIsStandardSelfConcordantOn
  refine ⟨hstd.comp_continuousAffineMap g, ?_⟩
  intro x hx u
  have hx_dom : g x ∈ dom := hx
  have hcont : ContDiffAt ℝ 2 F (g x) :=
    (hstd.contDiffOn.contDiffAt (hstd.isOpen_domain.mem_nhds hx_dom)).of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ F (g x) := hcont.differentiableAt (by norm_num)
  have hgradient : inner ℝ (∇ (F ∘ g) x) u =
      inner ℝ (∇ F (g x)) (g.contLinear u) := by
    rw [inner_gradient_left, inner_gradient_left]
    exact congrArg (fun A : E →L[ℝ] ℝ ↦ A u) (g.fderiv_comp hdiff)
  rw [hgradient, hessianQuadraticForm_comp_affine F g x u hcont]
  exact h.barrier_parameter_bound hx_dom (g.contLinear u)

/-- Precomposing a `ν`-self-concordant barrier on `dom` with an affine map `g` from a
finite-dimensional space gives a barrier on `g ⁻¹' dom` with the same parameter `ν`. -/
theorem comp_affineMap
    [FiniteDimensional ℝ E]
    {dom : Set E₁} {ν : NNReal} {F : E₁ → ℝ}
    (h : IsSelfConcordantBarrierOnWith dom ν F) (g : E →ᵃ[ℝ] E₁) :
    IsSelfConcordantBarrierOnWith (g ⁻¹' dom) ν (F ∘ g) :=
  h.comp_continuousAffineMap ⟨g, g.continuous_of_finiteDimensional⟩

end ConvexAnalysis.IsSelfConcordantBarrierOnWith
