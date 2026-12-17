/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.ConeCompositionBarrier.Jets
public import ReasLib.Analysis.Convex.Hessian.Operator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pullback of a barrier with a compatible nonlinear map

The two hypotheses on the repeated derivatives of the inner map are
directional. In the cone construction they follow from recession in
the outer domain and the compatibility inequality, respectively.
-/

public section

open ReasLib
open scoped Gradient

namespace ConvexAnalysis

variable {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {g : E → B} {Φ : B → ℝ} {F : E → ℝ} {x : E}

open scoped HessianLocalNorm

private theorem combine_cubic {p q b u : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hb : 0 ≤ b) (hu : 1 ≤ u) :
    2*p^3 + 3*p*b + 3*u*q*b + u^3 * (2*q^3) ≤
      2 * (Real.sqrt (p^2 + b + u^3*q^2))^3 := by
  let s := p^2 + b + u^3*q^2
  let t := p + u*q
  have h0 : 0 ≤ u := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have he := Real.sq_sqrt hs
  have h₁ : 0 ≤ 3 * t * (u^2 * (u-1) * q^2) := by
    have : 0 ≤ u - 1 := by linarith
    positivity
  have h₂ : 0 ≤ (Real.sqrt s - t)^2 * (2 * Real.sqrt s + t) := by positivity
  calc
    _ ≤ t*(3*s-t^2) := by
      unfold t s at *
      linarith only [h₁]
    _ ≤ 2*(Real.sqrt s)^3 := by
      conv_lhs => rw [← he]
      linarith only [h₂]

variable {D : Set E} {Q : Set B} {μ ν : NNReal}

private theorem norm_sq_of_barrier (hF : IsSelfConcordantBarrierOnWith D ν F)
    (hx : x ∈ D) (h : E) :
    ‖h‖[F; x]^2 = inner ℝ h (hessian F x h) :=
  Real.sq_sqrt (hF.toIsStandardSelfConcordantOn.hessian_posSemidef hx h)

private theorem pullback_cubic (hF : IsSelfConcordantBarrierOnWith D ν F)
    (hΦ : IsSelfConcordantBarrierOnWith Q μ Φ)
    (hx : x ∈ D) (hy : g x ∈ Q)
    (hg : ContDiffAt ℝ 3 g x) {u : ℝ} (hu : 1 ≤ u) (h : E)
    (ha : ‖secondDirectionalFDeriv g x h‖[Φ; g x] ≤
      inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h))
    (hc : |inner ℝ (∇ Φ (g x)) (thirdDirectionalFDeriv g x h)| ≤
      3*u*‖h‖[F; x]*inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h)) :
    |thirdDirectionalFDeriv (Φ ∘ g + u^3 • F) x h| ≤
      2 * ‖h‖[Φ ∘ g + u^3 • F; x]^3 := by
  let v := fderiv ℝ g x h
  let a := secondDirectionalFDeriv g x h
  let r := thirdDirectionalFDeriv g x h
  let b := inner ℝ (∇ Φ (g x)) a
  let p := ‖v‖[Φ; g x]
  let q := ‖h‖[F; x]
  have hp : 0 ≤ p := hessianLocalNorm_nonneg _ _ _
  have hq : 0 ≤ q := hessianLocalNorm_nonneg _ _ _
  have hb : 0 ≤ b := (hessianLocalNorm_nonneg _ _ _).trans ha
  have hu0 : 0 ≤ u := by linarith
  have hF₀ := hF.toIsStandardSelfConcordantOn
  have hΦ₀ := hΦ.toIsStandardSelfConcordantOn
  have hΦ' := hΦ₀.contDiffOn.contDiffAt (hΦ₀.isOpen_domain.mem_nhds hy)
  have hF' := hF₀.contDiffOn.contDiffAt (hF₀.isOpen_domain.mem_nhds hx)
  have h1 : |thirdDirectionalFDeriv Φ (g x) v| ≤ 2*p^3 := by
    simpa only [NNReal.coe_one, mul_one] using hΦ₀.third_deriv_bound hy v
  have h2 : |inner ℝ (hessian Φ (g x) v) a| ≤ p*b :=
    (abs_inner_hessian_le_localNorm_mul (hΦ₀.hessian_isPositive hy)).trans
      (mul_le_mul_of_nonneg_left ha hp)
  have h3 : |thirdDirectionalFDeriv F x h| ≤ 2*q^3 := by
    simpa only [NNReal.coe_one, mul_one] using hF₀.third_deriv_bound hx h
  obtain ⟨-, hH, hT⟩ := barrier_sum_derivatives (hΦ'.comp x hg) hF' (u^3) h
  have he : ‖h‖[Φ ∘ g + u^3 • F; x] = Real.sqrt (p^2 + b + u^3*q^2) := by
    unfold p q
    rw [hessianLocalNorm_def, hH, hessian_diagonal_comp hg hΦ',
      norm_sq_of_barrier hΦ hy, norm_sq_of_barrier hF hx]
  rw [he, hT, cubic_diagonal_comp hg hΦ']
  refine le_trans ?_ (combine_cubic hp hq hb hu)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ hc)
    refine (abs_add_le _ _).trans (add_le_add h1 ?_)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^3)]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The joint pullback theorem. The curvature of the image of each affine
line is controlled in the outer local norm. The additional cubic term is
measured in the inner local norm. -/
theorem IsSelfConcordantBarrierOnWith.pullback_add {U : Set E} {β : NNReal}
    (hF : IsSelfConcordantBarrierOnWith U ν F)
    (hΦ : IsSelfConcordantBarrierOnWith Q μ Φ)
    (ho : IsOpen D) (hd : Convex ℝ D) (hU : D ⊆ U)
    (hQ : Set.MapsTo g D Q) (hg : ContDiffOn ℝ 3 g D) (hu : 1 ≤ β)
    (ha : ∀ x ∈ D, ∀ h : E, ‖secondDirectionalFDeriv g x h‖[Φ; g x] ≤
      inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h))
    (hc : ∀ x ∈ D, ∀ h : E, |inner ℝ (∇ Φ (g x)) (thirdDirectionalFDeriv g x h)| ≤
      3*(β : ℝ)*‖h‖[F; x]*inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h)) :
    IsSelfConcordantBarrierOnWith D (μ + β^3*ν) (Φ ∘ g + (β : ℝ)^3 • F) := by
  let u : ℝ := β
  have hu₁ : 1 ≤ u := hu
  have hu₀ : 0 ≤ u := β.coe_nonneg
  have hF₀ := hF.toIsStandardSelfConcordantOn
  have hΦ₀ := hΦ.toIsStandardSelfConcordantOn
  have hF' := hF₀.contDiffOn.mono hU
  have hgΦ := hΦ₀.contDiffOn.comp hg hQ
  have hs : ContDiffOn ℝ 3 (Φ ∘ g + u^3 • F) D :=
    hgΦ.add (contDiffOn_const.smul hF')
  have hdiag (x : E) (hx : x ∈ D) (h : E) :
      inner ℝ h (hessian (Φ ∘ g + u^3 • F) x h) =
        inner ℝ (fderiv ℝ g x h) (hessian Φ (g x) (fderiv ℝ g x h)) +
        inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h) +
        u^3 * inner ℝ h (hessian F x h) := by
    have hn := ho.mem_nhds hx
    rw [(barrier_sum_derivatives (hgΦ.contDiffAt hn) (hF'.contDiffAt hn) (u^3) h).2.1,
      hessian_diagonal_comp (hg.contDiffAt hn)
        (hΦ₀.contDiffOn.contDiffAt (hΦ₀.isOpen_domain.mem_nhds (hQ hx)))]
  have hpos (x : E) (hx : x ∈ D) (h : E) :
      0 ≤ inner ℝ (∇ Φ (g x)) (secondDirectionalFDeriv g x h) :=
    (hessianLocalNorm_nonneg _ _ _).trans (ha x hx h)
  refine ⟨⟨ho, hs, ?_, ?_⟩, ?_⟩
  · refine (convexOn_iff_hessian_quadratic_form_nonneg ho hd
      (hs.of_le (by norm_num))).2 ?_
    intro x hx h
    rw [real_inner_comm, hdiag x hx]
    exact add_nonneg (add_nonneg (hΦ₀.hessian_posSemidef (hQ hx) _) (hpos x hx h))
      (mul_nonneg (by positivity) (hF₀.hessian_posSemidef (hU hx) _))
  · intro x hx h
    rw [NNReal.coe_one, mul_one]
    exact pullback_cubic hF hΦ (hU hx) (hQ hx) (hg.contDiffAt (ho.mem_nhds hx))
      hu₁ h (ha x hx h) (hc x hx h)
  · intro x hx h
    have hn := ho.mem_nhds hx
    have hp : inner ℝ (∇ (Φ ∘ g) x) h = inner ℝ (∇ Φ (g x)) (fderiv ℝ g x h) := by
      rw [inner_gradient_left, inner_gradient_left, fderiv_comp x
        ((hΦ₀.contDiffOn.contDiffAt (hΦ₀.isOpen_domain.mem_nhds (hQ hx))).differentiableAt
          (by norm_num)) ((hg.contDiffAt hn).differentiableAt (by norm_num))]
      rfl
    rw [(barrier_sum_derivatives (hgΦ.contDiffAt hn) (hF'.contDiffAt hn) (u^3) h).1,
      hdiag x hx, hp, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow]
    have h₁ := hΦ.barrier_parameter_bound (hQ hx) (fderiv ℝ g x h)
    have h₂ := mul_le_mul_of_nonneg_left (hF.barrier_parameter_bound (hU hx) h)
      (show 0 ≤ u^3 by positivity)
    change _ ≤ (μ : ℝ) + u^3 * (ν : ℝ)
    linarith only [h₁, h₂, hpos x hx h]

end ConvexAnalysis
