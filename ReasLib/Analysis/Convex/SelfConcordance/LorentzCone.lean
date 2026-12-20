/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Normed.LorentzCone.Epigraph
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.SelfConcordance.BarrierParameter

/-!
# A self-concordant barrier for the Lorentz cone

The function `(x, t) ↦ -log (t² - ‖x‖²)` has barrier parameter two on the
interior of the second-order cone over a real Hilbert space, with the
Hilbert product geometry. Along each line the slack inside the logarithm
is quadratic. Bounds on its coefficients control the third derivative
and the squared gradient pairing.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

public section

noncomputable section

open Set ConvexAnalysis
open scoped Gradient ConvexAnalysis.HessianLocalNorm

universe u

namespace LorentzCone

variable {E : Type u} [NormedAddCommGroup E]

/-- The logarithmic barrier `(x, t) ↦ -log (t^2 - ‖x‖^2)` on the second-order cone. -/
@[expose] def secondOrderConeBarrier : E × ℝ → ℝ :=
  fun p ↦ -Real.log (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ))

-- Proof sketch: unfold `secondOrderConeBarrier`.
/-- Evaluating `secondOrderConeBarrier` gives the negative logarithm of the Lorentz slack
`(x, t) ↦ -log (t^2 - ‖x‖^2)`. -/
@[simp]
theorem secondOrderConeBarrier_apply (p : E × ℝ) :
    secondOrderConeBarrier p =
      -Real.log (p.2 ^ (2 : ℕ) - ‖p.1‖ ^ (2 : ℕ)) := rfl

/-- The derivative of `t ↦ -log (φ₀ + δ t - (q / 2) t²)` at zero is `-δ / φ₀` when `φ₀ > 0`. -/
private theorem negLog_quadratic_model_firstDeriv_at_zero
    {phi0 delta quad : ℝ} (hphi : 0 < phi0) :
    deriv
        (fun t : ℝ ↦ -Real.log (phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ))) 0 =
      -delta / phi0 := by
  let q : ℝ → ℝ := fun t ↦ phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ)
  have hq0 : q 0 = phi0 := by
    simp [q]
  have hq_cont : ContDiffAt ℝ 3 q 0 := by
    -- The quadratic slack is polynomial, so the scalar chain rule applies up to order three.
    fun_prop
  have hq_deriv : deriv q = fun t : ℝ ↦ delta - quad * t := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ delta * s) delta t := by
      simpa [mul_comm] using (hasDerivAt_id t).const_mul delta
    have hquad :
        HasDerivAt (fun s : ℝ ↦ (quad / 2 : ℝ) * s ^ (2 : ℕ)) ((quad / 2 : ℝ) * (2 * t)) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 : ℕ)) (2 * t) t := by
        simpa [pow_two, two_mul] using (hasDerivAt_id' t).fun_pow 2
      simpa [mul_assoc] using hpow.const_mul (quad / 2 : ℝ)
    have hderiv :
        HasDerivAt q (0 + delta - (quad / 2 : ℝ) * (2 * t)) t := by
      exact (hasDerivAt_const t phi0).add hlin |>.sub hquad
    -- Normalize the derivative only after the chain rule has produced the stable polynomial form.
    have hderiv_eq := hderiv.deriv
    calc
      deriv q t = 0 + delta - (quad / 2 : ℝ) * (2 * t) := hderiv_eq
      _ = delta - quad * t := by ring
  have hq_hasDeriv : HasDerivAt q (deriv q 0) 0 := by
    exact (hq_cont.differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hlog_hasDeriv :
      HasDerivAt Real.log ((q 0)⁻¹) (q 0) := by
    simpa [hq0] using Real.hasDerivAt_log hphi.ne'
  have hcomp_deriv :
      deriv (fun t : ℝ ↦ -Real.log (q t)) 0 = -((q 0)⁻¹ * deriv q 0) := by
    have hcomp_log :
        deriv (fun t : ℝ ↦ Real.log (q t)) 0 = (q 0)⁻¹ * deriv q 0 := by
      simpa [Function.comp_def] using (hlog_hasDeriv.comp 0 hq_hasDeriv).deriv
    -- Differentiate `-log ∘ q` and rewrite the result through the basepoint data of `q`.
    calc
      deriv (fun t : ℝ ↦ -Real.log (q t)) 0
          = -deriv (fun t : ℝ ↦ Real.log (q t)) 0 := by
              simpa using (deriv.neg (f := fun t : ℝ ↦ Real.log (q t)) (x := 0))
      _ = -((q 0)⁻¹ * deriv q 0) := by
            rw [hcomp_log]
  calc
    deriv (fun t : ℝ ↦ -Real.log (phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ))) 0
        = deriv (fun t : ℝ ↦ -Real.log (q t)) 0 := by
            simp [q]
    _ = -((q 0)⁻¹ * deriv q 0) := hcomp_deriv
    _ = -(phi0⁻¹ * delta) := by
          rw [hq0, hq_deriv]
          ring
    _ = -delta / phi0 := by
          rw [div_eq_mul_inv]
          ring

/-- The second and third derivatives at zero of a negative logarithm of a quadratic
with positive constant term. -/
private theorem negLog_quadratic_model_directional_data_at_zero
    {phi0 delta quad : ℝ} (hphi : 0 < phi0) :
    iteratedDeriv 2
        (fun t : ℝ ↦ -Real.log (phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ))) 0 =
      delta ^ (2 : ℕ) / phi0 ^ (2 : ℕ) + quad / phi0 ∧
    iteratedDeriv 3
        (fun t : ℝ ↦ -Real.log (phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ))) 0 =
      -(2 * delta ^ (3 : ℕ) / phi0 ^ (3 : ℕ) + 3 * delta * quad / phi0 ^ (2 : ℕ)) := by
  let q : ℝ → ℝ := fun t ↦ phi0 + delta * t - (quad / 2 : ℝ) * t ^ (2 : ℕ)
  have hq0 : q 0 = phi0 := by
    simp [q]
  have hq_cont : ContDiffAt ℝ 3 q 0 := by
    -- The quadratic slack is a polynomial, so the scalar chain rule applies up to order three.
    fun_prop
  have hlog_cont : ContDiffAt ℝ 3 Real.log (q 0) := by
    -- Positivity at the basepoint keeps the logarithm away from its singularity.
    have hq0_ne : q 0 ≠ 0 := by
      simpa [hq0] using hphi.ne'
    exact Real.contDiffAt_log.2 hq0_ne
  have hq_deriv : deriv q = fun t : ℝ ↦ delta - quad * t := by
    ext t
    have hlin : HasDerivAt (fun s : ℝ ↦ delta * s) delta t := by
      simpa [mul_comm] using (hasDerivAt_id t).const_mul delta
    have hquad :
        HasDerivAt (fun s : ℝ ↦ (quad / 2 : ℝ) * s ^ (2 : ℕ)) ((quad / 2 : ℝ) * (2 * t)) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (2 : ℕ)) (2 * t) t := by
        simpa [pow_two, two_mul] using (hasDerivAt_id' t).fun_pow 2
      simpa [mul_assoc] using hpow.const_mul (quad / 2 : ℝ)
    have hderiv :
        HasDerivAt q (0 + delta - (quad / 2 : ℝ) * (2 * t)) t := by
      exact (hasDerivAt_const t phi0).add hlin |>.sub hquad
    -- Normalize the derivative only after the chain rule has produced the stable polynomial form.
    have hderiv_eq := hderiv.deriv
    calc
      deriv q t = 0 + delta - (quad / 2 : ℝ) * (2 * t) := hderiv_eq
      _ = delta - quad * t := by ring
  have hq_second : iteratedDeriv 2 q = fun t : ℝ ↦ -quad := by
    ext t
    calc
      iteratedDeriv 2 q t = deriv (deriv q) t := by
        simp [iteratedDeriv_succ]
      _ = deriv (fun s : ℝ ↦ delta - quad * s) t := by
        rw [hq_deriv]
      _ = -quad := by
        have hderiv : HasDerivAt (fun s : ℝ ↦ delta - quad * s) (-quad) t := by
          simpa [mul_comm] using
            (hasDerivAt_const t delta).fun_sub ((hasDerivAt_id' t).const_mul quad)
        exact hderiv.deriv
  have hq_third : iteratedDeriv 3 q 0 = 0 := by
    -- A quadratic scalar slack has vanishing third iterated derivative.
    calc
      iteratedDeriv 3 q 0 = deriv (iteratedDeriv 2 q) 0 := by
        simp [iteratedDeriv_succ]
      _ = deriv (fun t : ℝ ↦ -quad) 0 := by
        rw [hq_second]
      _ = 0 := by
        simp
  have hderiv_log : deriv Real.log = fun s : ℝ ↦ s⁻¹ := by
    ext s
    rw [Real.deriv_log]
  have hsecond_log :
      iteratedDeriv 2 Real.log phi0 = -(phi0 ^ (2 : ℕ))⁻¹ := by
    calc
      iteratedDeriv 2 Real.log phi0 = deriv (deriv Real.log) phi0 := by
              simp [iteratedDeriv_succ]
      _ = deriv (fun s : ℝ ↦ s⁻¹) phi0 := by
            rw [hderiv_log]
      _ = -(phi0 ^ (2 : ℕ))⁻¹ := by
            rw [deriv_inv]
  have hthird_log :
      iteratedDeriv 3 Real.log phi0 = 2 * (phi0 ^ (3 : ℕ))⁻¹ := by
    calc
      iteratedDeriv 3 Real.log phi0 = iteratedDeriv 2 (deriv Real.log) phi0 := by
              simp [iteratedDeriv_succ']
      _ = iteratedDeriv 2 (fun s : ℝ ↦ s⁻¹) phi0 := by
            rw [hderiv_log]
      _ = deriv^[2] Inv.inv phi0 := by
            rw [iteratedDeriv_eq_iterate]
      _ = 2 * phi0 ^ (-3 : ℤ) := by
            simpa using iter_deriv_inv 2 phi0
      _ = 2 * (phi0 ^ (3 : ℕ))⁻¹ := by
            rw [zpow_neg]
            field_simp [hphi.ne']
  have hcomp_two :
      iteratedDeriv 2 (fun t : ℝ ↦ Real.log (q t)) 0 =
        iteratedDeriv 2 Real.log (q 0) * deriv q 0 ^ (2 : ℕ) +
          deriv Real.log (q 0) * iteratedDeriv 2 q 0 := by
    -- Apply the scalar second-order chain rule to the quadratic slack.
    simpa [Function.comp_def] using
      (iteratedDeriv_comp_two
        (g := Real.log)
        (f := q)
        (x := 0)
        (hlog_cont.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))
        (hq_cont.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)))
  have hcomp_three :
      iteratedDeriv 3 (fun t : ℝ ↦ Real.log (q t)) 0 =
        iteratedDeriv 3 Real.log (q 0) * deriv q 0 ^ (3 : ℕ) +
          3 * iteratedDeriv 2 Real.log (q 0) * iteratedDeriv 2 q 0 * deriv q 0 +
          deriv Real.log (q 0) * iteratedDeriv 3 q 0 := by
    -- The third-order chain rule produces the cubic source-proof expression at the basepoint.
    simpa [Function.comp_def] using
      (iteratedDeriv_comp_three
        (g := Real.log)
        (f := q)
        (x := 0)
        hlog_cont
        hq_cont)
  have hsecond :
      iteratedDeriv 2 (fun t : ℝ ↦ -Real.log (q t)) 0 =
        delta ^ (2 : ℕ) / phi0 ^ (2 : ℕ) + quad / phi0 := by
    calc
      iteratedDeriv 2 (fun t : ℝ ↦ -Real.log (q t)) 0
          = -iteratedDeriv 2 (fun t : ℝ ↦ Real.log (q t)) 0 := by
              simp
      _ = -(iteratedDeriv 2 Real.log (q 0) * deriv q 0 ^ (2 : ℕ) +
              deriv Real.log (q 0) * iteratedDeriv 2 q 0) := by
            rw [hcomp_two]
      _ = -(-(phi0 ^ (2 : ℕ))⁻¹ * delta ^ (2 : ℕ) + phi0⁻¹ * (-quad)) := by
            rw [hq0, hsecond_log, hderiv_log, hq_deriv, hq_second]
            simp
      _ = delta ^ (2 : ℕ) / phi0 ^ (2 : ℕ) + quad / phi0 := by
            field_simp [hphi.ne']
            ring
  have hthird :
      iteratedDeriv 3 (fun t : ℝ ↦ -Real.log (q t)) 0 =
        -(2 * delta ^ (3 : ℕ) / phi0 ^ (3 : ℕ) + 3 * delta * quad / phi0 ^ (2 : ℕ)) := by
    calc
      iteratedDeriv 3 (fun t : ℝ ↦ -Real.log (q t)) 0
          = -iteratedDeriv 3 (fun t : ℝ ↦ Real.log (q t)) 0 := by
              simp
      _ = -(iteratedDeriv 3 Real.log (q 0) * deriv q 0 ^ (3 : ℕ) +
              3 * iteratedDeriv 2 Real.log (q 0) * iteratedDeriv 2 q 0 * deriv q 0 +
              deriv Real.log (q 0) * iteratedDeriv 3 q 0) := by
            rw [hcomp_three]
      _ = -(2 * (phi0 ^ (3 : ℕ))⁻¹ * delta ^ (3 : ℕ) +
            3 * (-(phi0 ^ (2 : ℕ))⁻¹) * (-quad) * delta +
            phi0⁻¹ * 0) := by
              rw [hq0, hthird_log, hsecond_log, hderiv_log, hq_deriv, hq_second, hq_third]
              simp
      _ = -(2 * delta ^ (3 : ℕ) / phi0 ^ (3 : ℕ) + 3 * delta * quad / phi0 ^ (2 : ℕ)) := by
            field_simp [hphi.ne']
            ring
  simpa [q] using And.intro hsecond hthird

variable [InnerProductSpace ℝ E]

/-- The second-order-cone barrier is `C³` at every interior point. -/
private theorem secondOrderConeBarrier_contDiffAt_three
    {p : WithLp 2 (E × ℝ)}
    (hp : WithLp.ofLp p ∈ interior (secondOrderCone E : Set (E × ℝ))) :
    ContDiffAt ℝ 3 (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p := by
  let slack : WithLp 2 (E × ℝ) → ℝ := fun q ↦ (WithLp.ofLp q).2 ^ (2 : ℕ) - inner ℝ (WithLp.ofLp q).1 (WithLp.ofLp q).1
  have hslack_pos : 0 < slack p := by
    -- On the cone interior the Lorentz slack stays strictly positive, so `log` is regular.
    simpa [slack, real_inner_self_eq_norm_sq] using slack_pos_of_mem_interior (WithLp.ofLp p) hp
  have hslack_cont : ContDiffAt ℝ 3 slack p := by
    -- The slack itself is polynomial in the coordinates and therefore `C³`.
    let sndMap : WithLp 2 (E × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ E ℝ
    let fstMap : WithLp 2 (E × ℝ) →L[ℝ] E := WithLp.fstL 2 ℝ E ℝ
    have hsnd : ContDiffAt ℝ 3 (fun q : WithLp 2 (E × ℝ) ↦ sndMap q) p :=
      sndMap.contDiff.contDiffAt
    have hfst : ContDiffAt ℝ 3 (fun q : WithLp 2 (E × ℝ) ↦ fstMap q) p :=
      fstMap.contDiff.contDiffAt
    have hsndSq : ContDiffAt ℝ 3 (fun q : WithLp 2 (E × ℝ) ↦ sndMap q * sndMap q) p :=
      hsnd.mul hsnd
    have hinner : ContDiffAt ℝ 3 (fun q : WithLp 2 (E × ℝ) ↦ inner ℝ (fstMap q) (fstMap q)) p :=
      hfst.inner ℝ hfst
    simpa [slack, sndMap, fstMap, pow_two] using hsndSq.sub hinner
  have hlog_cont : ContDiffAt ℝ 3 (fun q : WithLp 2 (E × ℝ) ↦ Real.log (slack q)) p := by
    exact (Real.contDiffAt_log.2 hslack_pos.ne').comp p hslack_cont
  -- Add the outer minus sign only after the positive scalar slack has been isolated.
  simpa [Function.comp_def, secondOrderConeBarrier, slack, real_inner_self_eq_norm_sq] using hlog_cont.neg

/-- The Lorentz barrier along a line is the negative logarithm of a scalar quadratic. -/
private theorem secondOrderConeBarrier_slice_eq (p u : WithLp 2 (E × ℝ)) :
    directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u =
      fun a : ℝ ↦
        -Real.log
          ((WithLp.ofLp p).2 ^ (2 : ℕ) - ‖(WithLp.ofLp p).1‖ ^ (2 : ℕ) +
            2 * ((WithLp.ofLp p).2 * (WithLp.ofLp u).2 - inner ℝ (WithLp.ofLp p).1 (WithLp.ofLp u).1) * a +
            ((WithLp.ofLp u).2 ^ (2 : ℕ) - ‖(WithLp.ofLp u).1‖ ^ (2 : ℕ)) * a ^ (2 : ℕ)) := by
  funext a
  -- Expand the line `p + a • u` and collect the constant, linear, and quadratic Lorentz terms.
  rw [directionalSlice, Function.comp_apply, secondOrderConeBarrier_apply]
  change
    -Real.log (((WithLp.ofLp p).2 + a * (WithLp.ofLp u).2) ^ (2 : ℕ) - ‖(WithLp.ofLp p).1 + a • (WithLp.ofLp u).1‖ ^ (2 : ℕ)) =
      -Real.log
        ((WithLp.ofLp p).2 ^ (2 : ℕ) - ‖(WithLp.ofLp p).1‖ ^ (2 : ℕ) +
          2 * ((WithLp.ofLp p).2 * (WithLp.ofLp u).2 - inner ℝ (WithLp.ofLp p).1 (WithLp.ofLp u).1) * a +
          ((WithLp.ofLp u).2 ^ (2 : ℕ) - ‖(WithLp.ofLp u).1‖ ^ (2 : ℕ)) * a ^ (2 : ℕ))
  congr 1
  congr 1
  have hnorm :
      ‖(WithLp.ofLp p).1 + a • (WithLp.ofLp u).1‖ ^ (2 : ℕ) =
        ‖(WithLp.ofLp p).1‖ ^ (2 : ℕ) + 2 * inner ℝ (WithLp.ofLp p).1 (WithLp.ofLp u).1 * a + ‖(WithLp.ofLp u).1‖ ^ (2 : ℕ) * a ^ (2 : ℕ) := by
    -- Expand the vector norm square through the inner product before collecting coefficients.
    calc
      ‖(WithLp.ofLp p).1 + a • (WithLp.ofLp u).1‖ ^ (2 : ℕ) = inner ℝ ((WithLp.ofLp p).1 + a • (WithLp.ofLp u).1) ((WithLp.ofLp p).1 + a • (WithLp.ofLp u).1) := by
          rw [← real_inner_self_eq_norm_sq]
      _ = inner ℝ (WithLp.ofLp p).1 (WithLp.ofLp p).1 + inner ℝ (WithLp.ofLp p).1 (a • (WithLp.ofLp u).1) + inner ℝ (a • (WithLp.ofLp u).1) (WithLp.ofLp p).1 +
            inner ℝ (a • (WithLp.ofLp u).1) (a • (WithLp.ofLp u).1) := by
              rw [inner_add_left, inner_add_right, inner_add_right]
              ring
      _ = ‖(WithLp.ofLp p).1‖ ^ (2 : ℕ) + 2 * inner ℝ (WithLp.ofLp p).1 (WithLp.ofLp u).1 * a + ‖(WithLp.ofLp u).1‖ ^ (2 : ℕ) * a ^ (2 : ℕ) := by
            rw [inner_smul_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
              real_inner_comm (WithLp.ofLp u).1 (WithLp.ofLp p).1, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            ring
  rw [hnorm]
  ring

variable [CompleteSpace E]

/-- The normalized line-slice coefficients give the gradient pairing, the Hessian quadratic
form, and the third directional derivative of the Lorentz barrier. -/
private theorem secondOrderConeBarrier_directional_data
    {p u : WithLp 2 (E × ℝ)}
    (hp : WithLp.ofLp p ∈ interior (secondOrderCone E : Set (E × ℝ))) :
    let x := WithLp.ofLp p
    let v := WithLp.ofLp u
    let s : ℝ := x.2 ^ (2 : ℕ) - ‖x.1‖ ^ (2 : ℕ)
    let c : ℝ := x.2 * v.2 - inner ℝ x.1 v.1
    let d : ℝ := v.2 ^ (2 : ℕ) - ‖v.1‖ ^ (2 : ℕ)
    let ω1 : ℝ := -(2 * c) / s
    let ω2 : ℝ := -(2 * d) / s
    inner ℝ (∇ (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p) u = ω1 ∧
      inner ℝ u (hessian (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u) = ω1 ^ (2 : ℕ) + ω2 ∧
      thirdDirectionalDerivative (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u =
        2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2 := by
  let x := WithLp.ofLp p
  let v := WithLp.ofLp u
  let s : ℝ := x.2 ^ (2 : ℕ) - ‖x.1‖ ^ (2 : ℕ)
  let c : ℝ := x.2 * v.2 - inner ℝ x.1 v.1
  let d : ℝ := v.2 ^ (2 : ℕ) - ‖v.1‖ ^ (2 : ℕ)
  let ω1 : ℝ := -(2 * c) / s
  let ω2 : ℝ := -(2 * d) / s
  have hs : 0 < s := by
    simpa [s, x] using slack_pos_of_mem_interior (WithLp.ofLp p) hp
  have hcont : ContDiffAt ℝ 3 (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p :=
    secondOrderConeBarrier_contDiffAt_three (p := p) hp
  have howners :=
    directionalSliceDerivativesAtZero_eq_ambientOwners (u := u) hcont
  have hslice :
      directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u =
        fun a : ℝ ↦
          -Real.log (s + (2 * c) * a - (((-2 * d) / 2 : ℝ) * a ^ (2 : ℕ))) := by
    calc
      directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u
          = fun a : ℝ ↦ -Real.log (s + 2 * c * a + d * a ^ (2 : ℕ)) := by
              simpa [s, c, d, x, v] using secondOrderConeBarrier_slice_eq p u
      _ = fun a : ℝ ↦
            -Real.log (s + (2 * c) * a - (((-2 * d) / 2 : ℝ) * a ^ (2 : ℕ))) := by
              funext a
              congr 1
              ring
  have hscalar1 :=
    negLog_quadratic_model_firstDeriv_at_zero
      (phi0 := s) (delta := 2 * c) (quad := -2 * d) hs
  have hscalar23 :=
    negLog_quadratic_model_directional_data_at_zero
      (phi0 := s) (delta := 2 * c) (quad := -2 * d) hs
  have hgrad_pair : inner ℝ (∇ (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p) u = ω1 := by
    -- Read the first derivative of the normalized Lorentz slice at `0`.
    calc
      inner ℝ (∇ (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p) u = deriv (directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u) 0 := by
        symm
        exact howners.1
      _ = deriv
            (fun a : ℝ ↦
              -Real.log (s + (2 * c) * a - (((-2 * d) / 2 : ℝ) * a ^ (2 : ℕ)))) 0 := by
              rw [hslice]
      _ = -(2 * c) / s := by
            simpa using hscalar1
      _ = ω1 := by
            simp [ω1]
  have hsecond :
      inner ℝ u (hessian (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u) = ω1 ^ (2 : ℕ) + ω2 := by
    -- The second directional derivative is exactly the scalar second derivative of the slice.
    calc
      inner ℝ u (hessian (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u)
          = iteratedDeriv 2 (directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u) 0 := by
              exact howners.2.1.symm
      _ = iteratedDeriv 2
            (fun a : ℝ ↦
              -Real.log (s + (2 * c) * a - (((-2 * d) / 2 : ℝ) * a ^ (2 : ℕ)))) 0 := by
              rw [hslice]
      _ = (2 * c) ^ (2 : ℕ) / s ^ (2 : ℕ) + (-2 * d) / s := by
            simpa using hscalar23.1
      _ = ω1 ^ (2 : ℕ) + ω2 := by
            dsimp [ω1, ω2]
            field_simp [hs.ne']
  have hthird :
      thirdDirectionalDerivative (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u =
        2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2 := by
    -- The third directional derivative matches the cubic source-proof expression for the slice.
    calc
      thirdDirectionalDerivative (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u
          = iteratedDeriv 3 (directionalSlice (secondOrderConeBarrier ∘ (WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ)) p u) 0 := by
              exact howners.2.2.symm
      _ = iteratedDeriv 3
            (fun a : ℝ ↦
              -Real.log (s + (2 * c) * a - (((-2 * d) / 2 : ℝ) * a ^ (2 : ℕ)))) 0 := by
              rw [hslice]
      _ = -(2 * (2 * c) ^ (3 : ℕ) / s ^ (3 : ℕ) + 3 * (2 * c) * (-2 * d) / s ^ (2 : ℕ)) := by
            simpa using hscalar23.2
      _ = 2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2 := by
            dsimp [ω1, ω2]
            field_simp [hs.ne']
            ring
  exact by
    simpa [s, c, d, x, v, ω1, ω2] using And.intro hgrad_pair (And.intro hsecond hthird)

/-- The scalar condition `0 ≤ ω₁² + 2 ω₂` bounds the cubic derivative by twice the
local norm cubed and the squared first derivative by twice the second derivative. -/
private theorem lorentz_slice_scalar_bounds
    (ω1 ω2 : ℝ) (hω : 0 ≤ ω1 ^ (2 : ℕ) + 2 * ω2) :
    |2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2| ≤
        2 * (Real.sqrt (ω1 ^ (2 : ℕ) + ω2)) ^ (3 : ℕ) ∧
      ω1 ^ (2 : ℕ) ≤ 2 * (ω1 ^ (2 : ℕ) + ω2) := by
  constructor
  · let total : ℝ := ω1 ^ (2 : ℕ) + ω2
    have htotal_nonneg : 0 ≤ total := by
      -- The weaker hypothesis still implies the square-root argument is nonnegative.
      dsimp [total]
      nlinarith [sq_nonneg ω1, hω]
    have hfactor_nonneg : 0 ≤ 3 * ω1 ^ (2 : ℕ) + 4 * ω2 := by
      -- Rewrite the remaining factor in terms of `ω1² + 2 ω2`.
      nlinarith [sq_nonneg ω1, hω]
    have hpoly :
        4 * total ^ (3 : ℕ) - (2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2) ^ (2 : ℕ) =
          ω2 ^ (2 : ℕ) * (3 * ω1 ^ (2 : ℕ) + 4 * ω2) := by
      dsimp [total]
      ring
    have hsq :
        (2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2) ^ (2 : ℕ) ≤ 4 * total ^ (3 : ℕ) := by
      have hrhs_nonneg :
          0 ≤ ω2 ^ (2 : ℕ) * (3 * ω1 ^ (2 : ℕ) + 4 * ω2) := by
        exact mul_nonneg (sq_nonneg ω2) hfactor_nonneg
      nlinarith [hpoly]
    have hright_sq :
        (2 * (Real.sqrt total) ^ (3 : ℕ)) ^ (2 : ℕ) = 4 * total ^ (3 : ℕ) := by
      calc
        (2 * (Real.sqrt total) ^ (3 : ℕ)) ^ (2 : ℕ)
            = 4 * ((Real.sqrt total) ^ (2 : ℕ)) ^ (3 : ℕ) := by
                ring
        _ = 4 * total ^ (3 : ℕ) := by
              rw [Real.sq_sqrt htotal_nonneg]
    have hsq' :
        |2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2| ^ (2 : ℕ) ≤
          (2 * (Real.sqrt total) ^ (3 : ℕ)) ^ (2 : ℕ) := by
      rw [sq_abs, hright_sq]
      exact hsq
    have hleft_nonneg : 0 ≤ |2 * ω1 ^ (3 : ℕ) + 3 * ω1 * ω2| := abs_nonneg _
    have hright_nonneg : 0 ≤ 2 * (Real.sqrt total) ^ (3 : ℕ) := by positivity
    nlinarith
  · -- The parameter bound is the linear consequence of `0 ≤ ω1² + 2 ω2`.
    nlinarith [hω]

-- On each line the logarithm has quadratic slack. The Lorentz discriminant controls
-- both the cubic derivative and the parameter bound.
/-- On the interior of the second-order cone of a complete real inner-product space,
`(x, t) ↦ -log (t² - ‖x‖²)` is a standard self-concordant barrier with parameter `2`,
using the L² product geometry. -/
theorem secondOrderConeBarrier_isSelfConcordantBarrierOnWith :
    ConvexAnalysis.IsSelfConcordantBarrierOnWith
      ((WithLp.ofLp : WithLp 2 (E × ℝ) → E × ℝ) ⁻¹'
        interior (secondOrderCone E : Set (E × ℝ)))
      2 (secondOrderConeBarrier ∘ WithLp.ofLp) := by
  let π : WithLp 2 (E × ℝ) ≃L[ℝ] E × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let dom : Set (WithLp 2 (E × ℝ)) := WithLp.ofLp ⁻¹' interior (secondOrderCone E : Set (E × ℝ))
  let F : WithLp 2 (E × ℝ) → ℝ := secondOrderConeBarrier ∘ WithLp.ofLp
  have hopen : IsOpen dom := isOpen_interior.preimage π.continuous
  have hconv : Convex ℝ dom := (secondOrderCone E).convex.interior.linear_preimage π.toLinearMap
  have hsmooth (p : WithLp 2 (E × ℝ)) (hp : p ∈ dom) : ContDiffAt ℝ 3 F p :=
    secondOrderConeBarrier_contDiffAt_three hp
  have hsmoothOn : ContDiffOn ℝ 3 F dom := fun p hp ↦ (hsmooth p hp).contDiffWithinAt
  have hquad (p : WithLp 2 (E × ℝ)) (hp : p ∈ dom) (u : WithLp 2 (E × ℝ)) :
      let x := WithLp.ofLp p
      let v := WithLp.ofLp u
      let s := x.2 ^ (2 : ℕ) - ‖x.1‖ ^ (2 : ℕ)
      let c := x.2 * v.2 - inner ℝ x.1 v.1
      let d := v.2 ^ (2 : ℕ) - ‖v.1‖ ^ (2 : ℕ)
      0 ≤ (-(2 * c) / s) ^ (2 : ℕ) + 2 * (-(2 * d) / s) := by
    let x := WithLp.ofLp p
    let v := WithLp.ofLp u
    let s := x.2 ^ (2 : ℕ) - ‖x.1‖ ^ (2 : ℕ)
    let c := x.2 * v.2 - inner ℝ x.1 v.1
    let d := v.2 ^ (2 : ℕ) - ‖v.1‖ ^ (2 : ℕ)
    have hs : 0 < s := slack_pos_of_mem_interior x hp
    have hdisc : 0 ≤ c ^ (2 : ℕ) - s * d := discriminant_nonneg (p := x) (u := v) hp
    change 0 ≤ (-(2 * c) / s) ^ (2 : ℕ) + 2 * (-(2 * d) / s)
    calc
      0 ≤ 4 * (c ^ (2 : ℕ) - s * d) / s ^ (2 : ℕ) :=
        div_nonneg (mul_nonneg (by norm_num) hdisc) (sq_nonneg s)
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hstd : ConvexAnalysis.IsStandardSelfConcordantOn dom F := by
    refine ⟨hopen, hsmoothOn, ?_, ?_⟩
    · refine (convexOn_iff_hessian_quadratic_form_nonneg hopen hconv
        (hsmoothOn.of_le (by norm_num))).2 ?_
      intro p hp u
      have h := hquad p hp u
      dsimp only at h
      have hdata := secondOrderConeBarrier_directional_data (p := p) (u := u) hp
      dsimp only at hdata
      change 0 ≤ inner ℝ (hessian F p u) u
      rw [real_inner_comm, show inner ℝ u (hessian F p u) = _ from hdata.2.1]
      have hnonneg := le_trans (sq_nonneg _) (lorentz_slice_scalar_bounds _ _ h).2
      linarith only [hnonneg]
    · intro p hp u
      have h := hquad p hp u
      dsimp only at h
      have hdata := secondOrderConeBarrier_directional_data (p := p) (u := u) hp
      dsimp only at hdata
      have hthird : ReasLib.thirdDirectionalFDeriv F p u = thirdDirectionalDerivative F p u :=
        (thirdDirectionalDerivative_eq_iteratedFDeriv (hsmooth p hp)).symm
      rw [hthird, show thirdDirectionalDerivative F p u = _ from hdata.2.2,
        ConvexAnalysis.hessianLocalNorm_def,
        show inner ℝ u (hessian F p u) = _ from hdata.2.1]
      simpa using (lorentz_slice_scalar_bounds _ _ h).1
  refine ⟨hstd, ?_⟩
  intro p hp
  have hPos : (hessian F p).IsPositive := hstd.hessian_isPositive hp
  refine (barrier_parameter_bound_iff_gradient_inner_sq_le hPos).2 ?_
  intro u
  have h := hquad p hp u
  dsimp only at h
  have hdata := secondOrderConeBarrier_directional_data (p := p) (u := u) hp
  dsimp only at hdata
  change (inner ℝ (∇ F p) u) ^ (2 : ℕ) ≤ (↑(2 : NNReal) : ℝ) * ConvexAnalysis.sigmaThree F p u
  rw [show inner ℝ (∇ F p) u = _ from hdata.1,
    ConvexAnalysis.sigmaThree_eq_inner_hessian F p u (hPos.inner_nonneg_right u),
    show inner ℝ u (hessian F p u) = _ from hdata.2.1]
  simpa using (lorentz_slice_scalar_bounds _ _ h).2

end LorentzCone
