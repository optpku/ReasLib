/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.CompositionPotential.SelfConcordance
public import ReasLib.Analysis.Convex.ConeCompositionBarrier.SecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Third derivatives of the cone composition barrier

For a slice with the second coordinate fixed, the third directional derivative
splits into the derivative of the composed potential and `β³` times that of the
inner barrier. Standard self-concordance of the outer potential and
`β`-compatibility of the inner map, together with the local norm and dual cone
conditions, give the one-sided estimate `D₃ ≤ 2 (√D₂)³` on that slice.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

public section

namespace ConvexAnalysis

open scoped Gradient

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃]

omit [CompleteSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃] [CompleteSpace E₃] in
/-- If the fixed-coordinate potential and inner barrier are C³ at x, the third directional
derivative of their composed barrier is the third derivative of the potential plus β³ times
the third derivative of the inner barrier. -/
theorem coneBarrier_slice_d3_eq_potential_add_barrier
    {F : E₁ → ℝ} {Φ : E₂ × E₃ → ℝ} {ξ : E₁ → E₂} {β : NNReal} {x h : E₁} {z : E₃}
    (hψ3 : ContDiffAt ℝ 3 (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x)
    (hF3 : ContDiffAt ℝ 3 F x) :
    thirdDirectionalDerivative
        (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
      thirdDirectionalDerivative (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h +
        ((β : ℝ) ^ (3 : ℕ)) * thirdDirectionalDerivative F x h := by
  have hline : ContDiffAt ℝ 3 (fun t : ℝ ↦ x + t • h) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hψ_slice :
      ContDiffAt ℝ 3
        (directionalSlice (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h) 0 := by
    have hψ_at_line :
        ContDiffAt ℝ 3 (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z))
          ((fun t : ℝ ↦ x + t • h) 0) := by
      simpa using hψ3
    exact ContDiffAt.fun_comp (g := fun x' : E₁ ↦ compositionPotential Φ ξ (x', z))
      (f := fun t : ℝ ↦ x + t • h) 0 hψ_at_line hline
  have hF_slice : ContDiffAt ℝ 3 (directionalSlice F x h) 0 := by
    have hF_at_line : ContDiffAt ℝ 3 F ((fun t : ℝ ↦ x + t • h) 0) := by
      simpa using hF3
    exact ContDiffAt.fun_comp (g := F) (f := fun t : ℝ ↦ x + t • h) 0 hF_at_line hline
  let g : ℝ → ℝ := ((β : ℝ) ^ (3 : ℕ)) • directionalSlice F x h
  have hg : ContDiffAt ℝ 3 g 0 := by
    exact ContDiffAt.const_smul ((β : ℝ) ^ (3 : ℕ)) hF_slice
  have hslice :
      directionalSlice (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h =
        directionalSlice (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x h + g := by
    -- Unfold the slice owner and isolate the scaled barrier summand.
    funext t
    simp only [g, directionalSlice_apply, coneCompositionBarrier_apply,
      compositionPotential_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  -- Differentiate the slice decomposition termwise.
  rw [thirdDirectionalDerivative, hslice, iteratedDeriv_add hψ_slice hg]
  simp only [g, iteratedDeriv_const_smul_field, smul_eq_mul, thirdDirectionalDerivative]

private theorem scaledBarrier_d3_le_sigmaThree
    {Q₁ : Set E₁} {F : E₁ → ℝ} {β : NNReal} {x h : E₁}
    (hF_self : IsStandardSelfConcordantOn (interior Q₁) F)
    (hx : x ∈ interior Q₁) :
    ((β : ℝ) ^ (3 : ℕ)) * thirdDirectionalDerivative F x h ≤
      2 * ((β : ℝ) * Real.sqrt (sigmaThree F x h)) ^ (3 : ℕ) := by
  have hF_third_abs :
      |thirdDirectionalDerivative F x h| ≤
        2 * (Real.sqrt (sigmaThree F x h)) ^ (3 : ℕ) := by
    rw [thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem hF_self.isOpen_domain
      hF_self.contDiffOn hx]
    simpa only [NNReal.coe_one, mul_one, sqrt_sigmaThree, ReasLib.thirdDirectionalFDeriv]
      using hF_self.third_deriv_bound hx h
  have hβ_cube_nonneg : 0 ≤ ((β : ℝ) ^ (3 : ℕ)) := by
    positivity
  calc
    ((β : ℝ) ^ (3 : ℕ)) * thirdDirectionalDerivative F x h
        ≤ ((β : ℝ) ^ (3 : ℕ)) * |thirdDirectionalDerivative F x h| := by
            exact mul_le_mul_of_nonneg_left (le_abs_self _) hβ_cube_nonneg
    _ ≤ ((β : ℝ) ^ (3 : ℕ)) * (2 * (Real.sqrt (sigmaThree F x h)) ^ (3 : ℕ)) := by
          exact mul_le_mul_of_nonneg_left hF_third_abs hβ_cube_nonneg
    _ = 2 * ((β : ℝ) * Real.sqrt (sigmaThree F x h)) ^ (3 : ℕ) := by
      ring

private theorem sigma_cubic_le
    {a b c u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ u) :
    2 * (Real.sqrt a) ^ (3 : ℕ) +
        3 * Real.sqrt a * b +
        3 * u * b * Real.sqrt c +
        2 * (u * Real.sqrt c) ^ (3 : ℕ) ≤
      2 * (Real.sqrt (a + b + u ^ (2 : ℕ) * c)) ^ (3 : ℕ) := by
  let p := Real.sqrt a
  let q := u * Real.sqrt c
  let s := a + b + u ^ (2 : ℕ) * c
  let t := p + q
  have hp : 0 ≤ p := by
    exact Real.sqrt_nonneg a
  have hq : 0 ≤ q := by
    exact mul_nonneg hu (Real.sqrt_nonneg c)
  have hs : 0 ≤ s := by
    dsimp [s]
    nlinarith
  have hs_eq : s = p ^ (2 : ℕ) + b + q ^ (2 : ℕ) := by
    -- Rewrite `s` in the polynomial variables `p = √a` and `q = u √c`.
    have ha_sq : a = p ^ (2 : ℕ) := by
      dsimp [p]
      symm
      simpa using Real.sq_sqrt ha
    have hq_sq : q ^ (2 : ℕ) = u ^ (2 : ℕ) * c := by
      dsimp [q]
      calc
        (u * Real.sqrt c) ^ (2 : ℕ) = u ^ (2 : ℕ) * (Real.sqrt c) ^ (2 : ℕ) := by
          ring
        _ = u ^ (2 : ℕ) * c := by
          rw [Real.sq_sqrt hc]
    dsimp [s]
    nlinarith [ha_sq, hq_sq]
  have ht_eq :
      t * (3 * s - t ^ (2 : ℕ)) =
        2 * p ^ (3 : ℕ) + 3 * p * b + 3 * b * q + 2 * q ^ (3 : ℕ) := by
    -- The left-hand side is exactly the textbook scalar expression in the variables `p` and `q`.
    dsimp [t]
    rw [hs_eq]
    ring
  have hfactor :
      2 * (Real.sqrt s) ^ (3 : ℕ) - t * (3 * s - t ^ (2 : ℕ)) =
        (Real.sqrt s - t) ^ (2 : ℕ) * (2 * Real.sqrt s + t) := by
    -- Factoring against `r = √s` produces a manifestly nonnegative remainder.
    have hs_sq : s = (Real.sqrt s) ^ (2 : ℕ) := by
      symm
      simpa using Real.sq_sqrt hs
    have hfactor' :
        2 * (Real.sqrt s) ^ (3 : ℕ) -
            t * (3 * ((Real.sqrt s) ^ (2 : ℕ)) - t ^ (2 : ℕ)) =
          (Real.sqrt s - t) ^ (2 : ℕ) * (2 * Real.sqrt s + t) := by
      ring
    rw [← hs_sq] at hfactor'
    exact hfactor'
  have hfactor_nonneg :
      0 ≤ (Real.sqrt s - t) ^ (2 : ℕ) * (2 * Real.sqrt s + t) := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith [Real.sqrt_nonneg s, hp, hq]
  have hbase : t * (3 * s - t ^ (2 : ℕ)) ≤ 2 * (Real.sqrt s) ^ (3 : ℕ) := by
    nlinarith [hfactor_nonneg, hfactor]
  -- Substitute back the sigma data.
  calc
    2 * (Real.sqrt a) ^ (3 : ℕ) +
        3 * Real.sqrt a * b +
        3 * u * b * Real.sqrt c +
        2 * (u * Real.sqrt c) ^ (3 : ℕ)
        =
          2 * p ^ (3 : ℕ) + 3 * p * b + 3 * b * q + 2 * q ^ (3 : ℕ) := by
            dsimp [p, q]
            ring
    _ = t * (3 * s - t ^ (2 : ℕ)) := by
      rw [ht_eq]
    _ ≤ 2 * (Real.sqrt s) ^ (3 : ℕ) :=
      hbase
    _ = 2 * (Real.sqrt (a + b + u ^ (2 : ℕ) * c)) ^ (3 : ℕ) := by
      dsimp [s]

/-- Let Φ be standard self-concordant on the interior of Q₂ in the coordinatewise L² geometry,
and let ξ be β-compatible with F on Q₁ relative to K. At an interior x with (ξ x, z) in
the interior of Q₂, assume the local norm of the negative lifted second derivative is at most
σ₂ and the negative first-coordinate gradient of Φ belongs to the inner dual of K. Then the
fixed-z slice of the composed barrier satisfies the one-sided bound D₃ ≤ 2 (√D₂)³ along h. -/
theorem coneBarrier_slice_d3_le
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal)
    (x : E₁) (z : E₃) (h : E₁)
    {Q₁ : Set E₁} {Q₂ : Set (E₂ × E₃)} {K : ConvexCone ℝ E₂}
    (hΦ : @IsStandardSelfConcordantOn (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) (interior Q₂) Φ)
    (hyz : (ξ x, z) ∈ interior Q₂)
    (hlocal : @hessianLocalNorm (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-(ReasLib.secondDirectionalFDeriv ξ x h, 0)) ≤ compositionPotentialSigmaTwo Φ ξ x z h)
    (hξ_compat : IsBetaCompatibleWith Q₁ K F β ξ) (hx : x ∈ interior Q₁)
    (hdual : -∇ (fun y : E₂ ↦ Φ (y, z)) (ξ x) ∈ ProperCone.innerDual (K : Set E₂)) :
    thirdDirectionalDerivative (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h ≤
      2 * (Real.sqrt (secondDirectionalDerivative
        (fun x' : E₁ ↦ coneCompositionBarrier F Φ ξ β (x', z)) x h)) ^ 3 := by
  rcases hξ_compat.selfConcordantBarrier with ⟨ν, hFbarrier⟩
  have hF_self := hFbarrier.toIsStandardSelfConcordantOn
  have hξ3 : ContDiffAt ℝ 3 ξ x :=
    hξ_compat.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx)
  have hF3 : ContDiffAt ℝ 3 F x :=
    hF_self.contDiffOn.contDiffAt (hF_self.isOpen_domain.mem_nhds hx)
  let group := L2Prod.normedAddCommGroupToProd E₂ E₃
  let space := L2Prod.normedSpaceToProd E₂ E₃ ℝ
  let innerSpace := L2Prod.innerProductSpaceToProd E₂ E₃
  let complete := L2Prod.completeSpaceToProd E₂ E₃
  have hopen := @IsSelfConcordantOnWith.isOpen_domain (E₂ × E₃)
    group innerSpace complete (interior Q₂) 1 Φ hΦ
  have hsmooth := @IsSelfConcordantOnWith.contDiffOn (E₂ × E₃)
    group innerSpace complete (interior Q₂) 1 Φ hΦ
  have hΦ_l2 := @ContDiffOn.contDiffAt ℝ _ (E₂ × E₃) group space
    ℝ _ _ (interior Q₂) Φ (ξ x, z) 3 hsmooth
    (@IsOpen.mem_nhds _ _ _ _ hopen hyz)
  have hpositive := @IsSelfConcordantOnWith.hessian_isPositive (E₂ × E₃)
    group innerSpace complete (interior Q₂) 1 Φ hΦ (ξ x, z) hyz
  -- Both transports preserve coordinates and together give the identity on the raw pair.
  let toLp :=
    @LinearIsometryEquiv.toContinuousLinearEquiv ℝ ℝ (E₂ × E₃) (WithLp 2 (E₂ × E₃))
      _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (L2Prod.seminormedAddCommGroupToProd E₂ E₃) _ Prod.instModule _
      (L2Prod.toLpLinearIsometryEquiv E₂ E₃)
  let toRaw := (WithLp.prodContinuousLinearEquiv 2 ℝ E₂ E₃).symm.trans toLp.symm
  have htransport := @ContinuousLinearEquiv.contDiff ℝ (E₂ × E₃) (E₂ × E₃) _
    Prod.normedAddCommGroup Prod.normedSpace group space 3 toRaw
  have hΦ3 : @ContDiffAt ℝ _ (E₂ × E₃) Prod.normedAddCommGroup Prod.normedSpace
      ℝ _ _ 3 Φ (ξ x, z) :=
    @ContDiffAt.comp ℝ (E₂ × E₃) (E₂ × E₃) ℝ _ Prod.normedAddCommGroup Prod.normedSpace group space _ _ toRaw Φ 3 (ξ x, z) hΦ_l2
      (@ContDiff.contDiffAt ℝ _ (E₂ × E₃) Prod.normedAddCommGroup Prod.normedSpace
        (E₂ × E₃) group space toRaw (ξ x, z) 3 htransport)
  have hψ3 : ContDiffAt ℝ 3 (fun x' : E₁ ↦ compositionPotential Φ ξ (x', z)) x :=
    @ContDiffAt.fun_comp ℝ E₁ (E₂ × E₃) ℝ _ _ _
      Prod.normedAddCommGroup Prod.normedSpace _ _ (fun t ↦ (ξ t, z)) Φ 3 x
      hΦ3 (hξ3.prodMk contDiffAt_const)
  have hcomp := compositionPotential_d3_le_sigmaBound hΦ hyz hlocal hξ_compat hx hdual
  have hbarrier := scaledBarrier_d3_le_sigmaThree (β := β) (h := h) hF_self hx
  have hσ₁ : 0 ≤ compositionPotentialSigmaOne Φ ξ x z h :=
    @ContinuousLinearMap.IsPositive.inner_nonneg_right ℝ (E₂ × E₃) _ group innerSpace
      _ hpositive (fderiv ℝ ξ x h, 0)
  have hσ₂ : 0 ≤ compositionPotentialSigmaTwo Φ ξ x z h :=
    (@hessianLocalNorm_nonneg (E₂ × E₃) (L2Prod.normedAddCommGroupToProd E₂ E₃)
      (L2Prod.innerProductSpaceToProd E₂ E₃) (L2Prod.completeSpaceToProd E₂ E₃) Φ (ξ x, z)
      (-(ReasLib.secondDirectionalFDeriv ξ x h, 0))).trans hlocal
  have hscalar := sigma_cubic_le hσ₁ hσ₂ (sigmaThree_nonneg F x h) β.2
  have hΦ2 := @ContDiffAt.of_le ℝ _ (E₂ × E₃) Prod.normedAddCommGroup Prod.normedSpace
    ℝ _ _ Φ (ξ x, z) 2 3 hΦ3 (by norm_num)
  have hD₂ := coneBarrier_slice_d2_ge_sigmaSum_add_betaSq_sigmaThree F Φ ξ β x z h
    hF_self hx (hξ3.of_le (by norm_num)) hΦ2 hξ_compat.one_le_parameter
  rw [coneBarrier_slice_d3_eq_potential_add_barrier hψ3 hF3]
  refine ((add_le_add hcomp hbarrier).trans hscalar).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hD₂) 3) (by norm_num)

end

end ConvexAnalysis
