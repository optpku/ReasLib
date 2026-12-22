/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Log-sum-exp smoothing of absolute linear forms

`absLinearLogSumExp` smooths the maximum of the absolute values of finitely many
linear forms by applying log-sum-exp to both signs of each form. The module proves
twice continuous differentiability and gives a gradient formula using normalized
signed exponential weights.

The second directional derivative and Hessian quadratic form are weighted
variances divided by the positive smoothing parameter. The quadratic form is
nonnegative, and the smoothing vanishes for an empty family.
-/

@[expose] public section

open scoped BigOperators Gradient

noncomputable section

universe u v

variable {ι : Type u}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Definitions

/-- The `i`-th symmetric exponential term
`exp (⟪aᵢ, x⟫ / μ) + exp (-⟪aᵢ, x⟫ / μ)` used in the smoothing formula. -/
def absLinearLogSumExpPairWeight
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E) : ℝ :=
  Real.exp (inner ℝ (a i) x / (μ : ℝ)) + Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))

-- Proof sketch: unfold `absLinearLogSumExpPairWeight`.
/-- Expanding `absLinearLogSumExpPairWeight μ a i x` gives the symmetric exponential summand
`exp (⟪aᵢ, x⟫ / μ) + exp (-⟪aᵢ, x⟫ / μ)`. -/
theorem absLinearLogSumExpPairWeight_eq
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E) :
    absLinearLogSumExpPairWeight μ a i x =
      Real.exp (inner ℝ (a i) x / (μ : ℝ)) + Real.exp (-(inner ℝ (a i) x / (μ : ℝ))) := rfl

/-- Each symmetric exponential summand is `C²`. -/
theorem absLinearLogSumExpPairWeight_contDiff [Fintype ι]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) :
    ContDiff ℝ 2 (absLinearLogSumExpPairWeight μ a i) := by
  -- Rewrite the scalar input map as a scaled continuous linear functional.
  have hlin : ContDiff ℝ 2 (fun x : E ↦ inner ℝ (a i) x / (μ : ℝ)) := by
    convert
      (((((1 / (μ : ℝ)) : ℝ) • innerSL ℝ (a i)).contDiff : ContDiff ℝ 2
        ((((1 / (μ : ℝ)) : ℝ) • innerSL ℝ (a i))))) using 1
    funext x
    simp [div_eq_mul_inv, mul_comm]
  -- Each branch is an exponential of that affine-linear scalar map.
  exact hlin.exp.add hlin.neg.exp

/-- Along an affine line, one symmetric exponential summand has
second derivative equal to its value times the squared normalized direction coefficient. -/
private theorem absLinearLogSumExpPairWeight_slice_secondDeriv_zero [Fintype ι] [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x h : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) 0 =
      ((1 / (μ : ℝ)) ^ (2 : ℕ)) * (inner ℝ (a i) h) ^ (2 : ℕ) *
        absLinearLogSumExpPairWeight μ a i x := by
  let c : ℝ := inner ℝ (a i) h / (μ : ℝ)
  let d : ℝ := inner ℝ (a i) x / (μ : ℝ)
  have hexp_affine (c d : ℝ) :
      iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (c * t + d)) 0 = c ^ (2 : ℕ) * Real.exp d := by
    have hfun : (fun t : ℝ ↦ Real.exp (c * t + d)) =
        Real.exp d • (fun t : ℝ ↦ Real.exp (c * t)) := by
      funext t
      simp only [Real.exp_add, Pi.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    rw [hfun, iteratedDeriv_const_smul_field, iteratedDeriv_exp_const_mul]
    simp [smul_eq_mul, mul_comm]
  have hsplit :
      (fun t : ℝ ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) =
        fun t : ℝ ↦ Real.exp (c * t + d) + Real.exp ((-c) * t + (-d)) := by
    -- Expand the line slice into the two affine exponential branches.
    funext t
    have harg : inner ℝ (a i) (x + t • h) / (μ : ℝ) = c * t + d := by
      simp [c, d, inner_add_right, inner_smul_right, div_eq_mul_inv, mul_comm]
      ring_nf
    have hneg : -(c * t + d) = (-c) * t + (-d) := by ring
    rw [absLinearLogSumExpPairWeight_eq, harg, hneg]
  have hcont₁ : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp (c * t + d)) 0 := by
    fun_prop
  have hcont₂ : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.exp ((-c) * t + (-d))) 0 := by
    fun_prop
  -- Differentiate the two branches separately, then reassemble them into the symmetric weight.
  calc
    iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) 0
        = iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (c * t + d) + Real.exp ((-c) * t + (-d))) 0 := by
            rw [hsplit]
    _ = iteratedDeriv 2 (fun t : ℝ ↦ Real.exp (c * t + d)) 0 +
          iteratedDeriv 2 (fun t : ℝ ↦ Real.exp ((-c) * t + (-d))) 0 := by
            exact iteratedDeriv_fun_add hcont₁ hcont₂
    _ = c ^ (2 : ℕ) * (Real.exp d + Real.exp (-d)) := by
          rw [hexp_affine, hexp_affine]
          ring
    _ = ((1 / (μ : ℝ)) ^ (2 : ℕ)) * (inner ℝ (a i) h) ^ (2 : ℕ) *
          (Real.exp d + Real.exp (-d)) := by
          have hc : c = (1 / (μ : ℝ)) * inner ℝ (a i) h := by
            simp [c, div_eq_mul_inv, mul_comm]
          rw [hc]
          ring
    _ = ((1 / (μ : ℝ)) ^ (2 : ℕ)) * (inner ℝ (a i) h) ^ (2 : ℕ) *
          absLinearLogSumExpPairWeight μ a i x := by
          rw [absLinearLogSumExpPairWeight]

end Definitions

section FiniteFamily

variable [Fintype ι]

/-- The normalization factor
`ω_μ(x) = ∑ᵢ [exp (⟪aᵢ, x⟫ / μ) + exp (-⟪aᵢ, x⟫ / μ)]`. -/
def absLinearLogSumExpOmega
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E) : ℝ :=
  ∑ i, absLinearLogSumExpPairWeight μ a i x

-- Proof sketch: unfold `absLinearLogSumExpOmega`.
/-- Expanding `absLinearLogSumExpOmega μ a x` gives the finite sum of the symmetric exponential
terms. -/
theorem absLinearLogSumExpOmega_eq
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E) :
    absLinearLogSumExpOmega μ a x = ∑ i, absLinearLogSumExpPairWeight μ a i x := rfl

/-- The coefficient
`λ_μ⁽ⁱ⁾(x) = (exp (⟪aᵢ, x⟫ / μ) - exp (-⟪aᵢ, x⟫ / μ)) / ω_μ(x)` appearing in the gradient
representation. -/
def absLinearLogSumExpLambda
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E) : ℝ :=
  (Real.exp (inner ℝ (a i) x / (μ : ℝ)) - Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) /
    absLinearLogSumExpOmega μ a x

-- Proof sketch: unfold `absLinearLogSumExpLambda`.
/-- Expanding `absLinearLogSumExpLambda μ a i x` gives the normalized signed exponential
difference. -/
theorem absLinearLogSumExpLambda_eq
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (i : ι) (x : E) :
    absLinearLogSumExpLambda μ a i x =
      (Real.exp (inner ℝ (a i) x / (μ : ℝ)) - Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) /
        absLinearLogSumExpOmega μ a x := rfl

/-- The smoothing function
`f_μ(x) = μ log (∑ᵢ [exp (⟪aᵢ, x⟫ / μ) + exp (-⟪aᵢ, x⟫ / μ)])`
for the maximal absolute value of the linear forms `x ↦ ⟪aᵢ, x⟫`. -/
def absLinearLogSumExp
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) : E → ℝ :=
  fun x ↦ (μ : ℝ) * Real.log (absLinearLogSumExpOmega μ a x)

-- Proof sketch: unfold `absLinearLogSumExp`.
/-- Evaluating `absLinearLogSumExp μ a` at `x` gives
`μ log (absLinearLogSumExpOmega μ a x)`. -/
theorem absLinearLogSumExp_apply
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E) :
    absLinearLogSumExp μ a x = (μ : ℝ) * Real.log (absLinearLogSumExpOmega μ a x) := rfl

/-- The normalizing sum `ω_μ` is `C²`. -/
theorem absLinearLogSumExpOmega_contDiff
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) :
    ContDiff ℝ 2 (absLinearLogSumExpOmega μ a) := by
  -- The finite sum is smooth because every summand is smooth.
  change ContDiff ℝ 2 (fun x ↦ ∑ i, absLinearLogSumExpPairWeight μ a i x)
  exact (ContDiff.sum (s := Finset.univ)
      (f := fun i ↦ absLinearLogSumExpPairWeight μ a i)
      (fun i hi ↦ absLinearLogSumExpPairWeight_contDiff μ a i))

/-- If the index family is empty, the smoothing function vanishes. -/
theorem absLinearLogSumExp_eq_zero_of_isEmpty
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (hι : IsEmpty ι) :
    absLinearLogSumExp μ a = fun _ ↦ 0 := by
  have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hι
  funext x
  simp only [absLinearLogSumExp_apply, absLinearLogSumExpOmega_eq, huniv, Finset.sum_empty,
    Real.log_zero, mul_zero]

/-- For a nonempty finite family, the normalizer `ω_μ(x)` is
strictly positive. -/
theorem absLinearLogSumExpOmega_pos
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) [nonempty : Nonempty ι] (x : E) :
    0 < absLinearLogSumExpOmega μ a x := by
  -- Every summand is the sum of two positive exponentials, so the finite sum is positive.
  refine Finset.sum_pos (fun i _ ↦ ?_) (@Finset.univ_nonempty ι _ nonempty)
  exact add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Differentiating the scalar slice of `ω_μ` at `0` produces the
signed exponential moment scaled by the reciprocal smoothing parameter. -/
private theorem absLinearLogSumExpOmega_slice_hasDerivAt_zero
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E) :
    HasDerivAt (fun t : ℝ ↦ absLinearLogSumExpOmega μ a (x + t • h))
      ((1 / (μ : ℝ)) *
        ∑ i,
          (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
            Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
            inner ℝ (a i) h) 0 := by
  -- Differentiate each finite summand on the slice and then sum the resulting scalar derivatives.
  simpa [absLinearLogSumExpOmega, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using
    (HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i t ↦ absLinearLogSumExpPairWeight μ a i (x + t • h))
      (A' := fun i ↦
        (1 / (μ : ℝ)) *
          (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
            Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
            inner ℝ (a i) h)
      (x := 0)
      (fun i hi ↦ by
        -- The inner product restricts to an affine scalar function on the line.
        have hinner : HasDerivAt (fun t : ℝ ↦ inner ℝ (a i) (x + t • h))
            (inner ℝ (a i) h) 0 := by
          simpa only [inner_add_right, real_inner_smul_right, one_mul] using
            (((hasDerivAt_id' (0 : ℝ)).mul_const (inner ℝ (a i) h)).const_add
              (inner ℝ (a i) x))
        have hu : HasDerivAt (fun t : ℝ ↦ inner ℝ (a i) (x + t • h) / (μ : ℝ))
            ((1 / (μ : ℝ)) * inner ℝ (a i) h) 0 := by
          rw [one_div, mul_comm (μ : ℝ)⁻¹, ← div_eq_mul_inv]
          exact hinner.div_const (μ : ℝ)
        have hsum := hu.exp.fun_add hu.fun_neg.exp
        -- The two scalar derivatives combine into the signed numerator from `λ_μ^{(i)}`.
        simpa [absLinearLogSumExpPairWeight, zero_smul, sub_eq_add_neg, mul_add, add_mul,
          mul_comm, mul_left_comm, mul_assoc] using hsum))

/-- For `μ > 0`, the finite-family smoothing function
`f_μ(x) = μ log (∑ᵢ [exp (⟪aᵢ, x⟫ / μ) + exp (-⟪aᵢ, x⟫ / μ)])`
is twice continuously differentiable on a real inner product space. For a nonempty family,
the normalizing sum of smooth exponential terms is positive everywhere, allowing composition
with the logarithm. The empty-family smoothing is constant. -/
theorem absLinearLogSumExp_contDiff
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) :
    ContDiff ℝ 2 (absLinearLogSumExp μ a) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- In the empty branch the smoothing is the zero function, hence trivially smooth.
    simpa [absLinearLogSumExp_eq_zero_of_isEmpty μ a hι] using (contDiff_const : ContDiff ℝ 2 fun _ : E ↦ (0 : ℝ))
  · -- In the nonempty branch, `ω_μ` never vanishes, so `log ∘ ω_μ` is `C²`.
    have hlog :
        ContDiff ℝ 2 (fun x : E ↦ Real.log (absLinearLogSumExpOmega μ a x)) :=
      ContDiff.log (absLinearLogSumExpOmega_contDiff μ a)
        (fun x ↦ (absLinearLogSumExpOmega_pos μ a (nonempty := hι) x).ne')
    change ContDiff ℝ 2 (fun x ↦ (μ : ℝ) * Real.log (absLinearLogSumExpOmega μ a x))
    simpa only [smul_eq_mul] using (ContDiff.const_smul (μ : ℝ) hlog)

section Differential

variable [CompleteSpace E]

-- Proof sketch: differentiate `absLinearLogSumExp μ a x = μ log (ω_μ(x))`; the derivative of
-- `ω_μ` is the sum of the signed exponential coefficients times `aᵢ`, and dividing by `ω_μ(x)`
-- yields the coefficient `absLinearLogSumExpLambda μ a i x` in front of each `aᵢ`.
/-- For `μ > 0`, the gradient of the smoothing function is the weighted sum
`∇ f_μ(x) = ∑ᵢ λ_μ⁽ⁱ⁾(x) aᵢ`, equivalently giving the directional pairing formula
`⟪∇ f_μ(x), h⟫ = ∑ᵢ λ_μ⁽ⁱ⁾(x) ⟪aᵢ, h⟫`. -/
theorem absLinearLogSumExp_gradient_eq
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x : E) :
    ∇ (absLinearLogSumExp μ a) x =
      ∑ i, absLinearLogSumExpLambda μ a i x • a i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- The empty-family branch is the zero function, so both sides vanish.
    have hzero : absLinearLogSumExp μ a = fun _ ↦ 0 :=
      absLinearLogSumExp_eq_zero_of_isEmpty μ a hι
    have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hι
    simp only [hzero, gradient_fun_const, huniv, Finset.sum_empty]
  · -- First identify the directional derivative with the scalar textbook pairing formula.
    have hdiff : DifferentiableAt ℝ (absLinearLogSumExp μ a) x :=
      (absLinearLogSumExp_contDiff μ a).differentiable (by norm_num) x
    apply ext_inner_right ℝ
    intro h
    have hωx : absLinearLogSumExpOmega μ a x ≠ 0 :=
      (absLinearLogSumExpOmega_pos μ a (nonempty := hι) x).ne'
    have hsliceOmega :=
      absLinearLogSumExpOmega_slice_hasDerivAt_zero (μ := μ) (a := a) x h
    have hsliceLog :
        HasDerivAt (fun t : ℝ ↦ Real.log (absLinearLogSumExpOmega μ a (x + t • h)))
          (((1 / (μ : ℝ)) *
            ∑ i,
              (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
                Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
                inner ℝ (a i) h) /
            absLinearLogSumExpOmega μ a x) 0 := by
      -- The logarithmic derivative contributes a division by `ω_μ(x)`.
      simpa [zero_smul] using hsliceOmega.log (by simpa [zero_smul] using hωx)
    have hslice :
        HasDerivAt (fun t : ℝ ↦ absLinearLogSumExp μ a (x + t • h))
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) 0 := by
      -- Multiplying by `μ` cancels the prefactor `1 / μ` from the derivative of `ω_μ`.
      have hmul :
          HasDerivAt (fun t : ℝ ↦ absLinearLogSumExp μ a (x + t • h))
            ((μ : ℝ) *
              (((1 / (μ : ℝ)) *
                ∑ i,
                  (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
                    Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
                    inner ℝ (a i) h) /
                absLinearLogSumExpOmega μ a x)) 0 := by
        simpa [absLinearLogSumExp] using hsliceLog.const_mul (μ : ℝ)
      convert hmul using 1
      have hμ : (μ : ℝ) ≠ 0 := μ.property.ne'
      field_simp [hμ, hωx]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [absLinearLogSumExpLambda]
      field_simp [hωx]
    have hline :
        lineDeriv ℝ (absLinearLogSumExp μ a) x h =
          ∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h := by
      exact (show HasLineDerivAt ℝ (absLinearLogSumExp μ a)
        (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) x h by
        simpa [HasLineDerivAt] using hslice).lineDeriv
    -- Convert the line derivative into the Fréchet derivative, then into the gradient pairing.
    calc
      inner ℝ (∇ (absLinearLogSumExp μ a) x) h
        = fderiv ℝ (absLinearLogSumExp μ a) x h := by
            exact inner_gradient_left
      _ = lineDeriv ℝ (absLinearLogSumExp μ a) x h := by
            exact hdiff.lineDeriv_eq_fderiv.symm
      _ = ∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h := hline
      _ = inner ℝ (∑ i, absLinearLogSumExpLambda μ a i x • a i) h := by
            simp [sum_inner, inner_smul_left]

end Differential

/-- The second slice derivative of the normalizing factor `ω_μ`
is the sum of the summand second derivatives. -/
private theorem absLinearLogSumExpOmega_slice_secondDeriv_zero [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E) :
    iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpOmega μ a (x + t • h)) 0 =
      ((1 / (μ : ℝ)) ^ (2 : ℕ)) *
        ∑ i, (inner ℝ (a i) h) ^ (2 : ℕ) * absLinearLogSumExpPairWeight μ a i x := by
  have hsum :
      iteratedDeriv 2 (fun t : ℝ ↦ ∑ i, absLinearLogSumExpPairWeight μ a i (x + t • h)) 0 =
        ∑ i, iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) 0 := by
    -- The iterated derivative commutes with the finite sum because each sliced summand is `C²`.
    simpa using
      (iteratedDeriv_fun_sum (n := 2) (I := Finset.univ)
        (f := fun i t ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) (x := 0)
        (fun i hi ↦ by
          have hline : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • h) := by
            fun_prop
          exact (absLinearLogSumExpPairWeight_contDiff μ a i).contDiffAt.comp 0 hline.contDiffAt))
  -- Expand `ω_μ` as a finite sum, then substitute the single-summand second derivative formula.
  calc
    iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpOmega μ a (x + t • h)) 0
        = ∑ i, iteratedDeriv 2 (fun t : ℝ ↦ absLinearLogSumExpPairWeight μ a i (x + t • h)) 0 := by
            simpa [absLinearLogSumExpOmega] using hsum
    _ = ∑ i,
          ((1 / (μ : ℝ)) ^ (2 : ℕ)) * (inner ℝ (a i) h) ^ (2 : ℕ) *
            absLinearLogSumExpPairWeight μ a i x := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [absLinearLogSumExpPairWeight_slice_secondDeriv_zero]
    _ = ((1 / (μ : ℝ)) ^ (2 : ℕ)) *
          ∑ i, (inner ℝ (a i) h) ^ (2 : ℕ) * absLinearLogSumExpPairWeight μ a i x := by
          simpa [mul_assoc] using
            (Finset.mul_sum Finset.univ
              (fun i ↦ (inner ℝ (a i) h) ^ (2 : ℕ) * absLinearLogSumExpPairWeight μ a i x)
              ((1 / (μ : ℝ)) ^ (2 : ℕ))).symm

/-- Differentiating the scalar slice of `μ log (ω_μ)` twice gives
the normalized weighted second moment minus the squared signed mean, scaled by `1 / μ`. -/
theorem absLinearLogSumExp_secondDirectionalDerivative_eq [CompleteSpace E]
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E) :
    secondDirectionalDerivative (absLinearLogSumExp μ a) x h =
      (1 / (μ : ℝ)) *
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x -
        (1 / (μ : ℝ)) *
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have huniv : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty_iff.mpr hι
    -- In the empty-family branch the smoothing is identically zero, so every second slice
    -- derivative and every finite sum in the formula vanishes.
    have hzero : absLinearLogSumExp μ a = fun _ ↦ 0 :=
      absLinearLogSumExp_eq_zero_of_isEmpty μ a hι
    have hleft : secondDirectionalDerivative (absLinearLogSumExp μ a) x h = 0 := by
      rw [hzero]
      rw [secondDirectionalDerivative]
      change iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0
      simp
    simp only [hleft, huniv, Finset.sum_empty, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  · let omegaSlice : ℝ → ℝ := fun t ↦ absLinearLogSumExpOmega μ a (x + t • h)
    let signedMoment : ℝ :=
      ∑ i,
        (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
          Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
          inner ℝ (a i) h
    let quadraticMoment : ℝ :=
      ∑ i, (inner ℝ (a i) h) ^ (2 : ℕ) * absLinearLogSumExpPairWeight μ a i x
    have hμ : (μ : ℝ) ≠ 0 := μ.property.ne'
    have homega_pos : 0 < absLinearLogSumExpOmega μ a x :=
      absLinearLogSumExpOmega_pos μ a (nonempty := hι) x
    have hω_cont : ContDiffAt ℝ 2 omegaSlice 0 := by
      -- Restrict the `C²` normalizing factor to the affine line through `x` in direction `h`.
      have hline : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • h) := by
        fun_prop
      exact (absLinearLogSumExpOmega_contDiff μ a).contDiffAt.comp 0 hline.contDiffAt
    have hω' : deriv omegaSlice 0 = (1 / (μ : ℝ)) * signedMoment := by
      -- The first derivative of the normalizing slice is the signed exponential moment.
      simpa [omegaSlice, signedMoment] using
        (absLinearLogSumExpOmega_slice_hasDerivAt_zero (μ := μ) (a := a) x h).deriv
    have hω'' : iteratedDeriv 2 omegaSlice 0 = ((1 / (μ : ℝ)) ^ (2 : ℕ)) * quadraticMoment := by
      -- The second derivative is the quadratic moment of the symmetric weights.
      simpa [omegaSlice, quadraticMoment] using
        absLinearLogSumExpOmega_slice_secondDeriv_zero (μ := μ) (a := a) x h
    have hω₀ : omegaSlice 0 = absLinearLogSumExpOmega μ a x := by
      simp [omegaSlice]
    have hlog₂ := Real.iteratedDeriv_two_log_comp_of_pos hω_cont
      (hω₀.symm ▸ homega_pos)
    have hmoment :
        quadraticMoment / absLinearLogSumExpOmega μ a x =
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x := by
      -- Move the constant denominator `ω_μ(x)` term-by-term inside the finite sum.
      change
        (∑ i, (inner ℝ (a i) h) ^ (2 : ℕ) * absLinearLogSumExpPairWeight μ a i x) /
            absLinearLogSumExpOmega μ a x =
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [div_eq_mul_inv]
      ring
    have hlambda :
        signedMoment / absLinearLogSumExpOmega μ a x =
          ∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h := by
      -- Rewrite each signed numerator term through the normalized coefficient `λ_μ^{(i)}(x)`.
      change
        (∑ i,
          (Real.exp (inner ℝ (a i) x / (μ : ℝ)) -
            Real.exp (-(inner ℝ (a i) x / (μ : ℝ)))) *
            inner ℝ (a i) h) /
          absLinearLogSumExpOmega μ a x =
        ∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [absLinearLogSumExpLambda, div_eq_mul_inv]
      ring
    have hconstmul :
        iteratedDeriv 2 (fun t : ℝ ↦ (μ : ℝ) * Real.log (omegaSlice t)) 0 =
          (μ : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ Real.log (omegaSlice t)) 0 := by
      simp only [← smul_eq_mul (μ : ℝ), iteratedDeriv_fun_const_smul_field]
    have hslice :
        directionalSlice (absLinearLogSumExp μ a) x h = fun t : ℝ ↦ (μ : ℝ) * Real.log (omegaSlice t) := by
      funext t
      simp [directionalSlice, absLinearLogSumExp, omegaSlice]
    -- Put the scalar `log` second-derivative formula into the moment-minus-square form.
    calc
      secondDirectionalDerivative (absLinearLogSumExp μ a) x h
          = iteratedDeriv 2 (fun t : ℝ ↦ (μ : ℝ) * Real.log (omegaSlice t)) 0 := by
              rw [secondDirectionalDerivative, hslice]
      _ = (μ : ℝ) * iteratedDeriv 2 (fun t : ℝ ↦ Real.log (omegaSlice t)) 0 := hconstmul
      _ = (μ : ℝ) *
            ((((1 / (μ : ℝ)) ^ (2 : ℕ)) * quadraticMoment) / absLinearLogSumExpOmega μ a x -
              (((1 / (μ : ℝ)) * signedMoment) ^ (2 : ℕ)) /
                (absLinearLogSumExpOmega μ a x) ^ (2 : ℕ)) := by
            rw [hlog₂, hω', hω'', hω₀]
      _ = (1 / (μ : ℝ)) * (quadraticMoment / absLinearLogSumExpOmega μ a x) -
            (1 / (μ : ℝ)) * (signedMoment / absLinearLogSumExpOmega μ a x) ^ (2 : ℕ) := by
            field_simp [hμ, homega_pos.ne']
      _ = (1 / (μ : ℝ)) *
            ∑ i,
              ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
                absLinearLogSumExpPairWeight μ a i x -
          (1 / (μ : ℝ)) *
            (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ) := by
            rw [hmoment, hlambda]

section Hessian

variable [CompleteSpace E]

-- Proof sketch: apply the Hessian identity for `μ log (ω_μ)`:
-- `∇²(μ log ω_μ) = μ (ω_μ⁻¹ ∇²ω_μ - ω_μ⁻² ∇ω_μ ⊗ ∇ω_μ)`. Evaluating the resulting bilinear form
-- on `(h, h)` gives the weighted second-moment term minus the square of the gradient pairing.
/-- The Hessian quadratic form of the smoothing function in direction `h` is the
normalized weighted second moment of the directional pairings minus their squared signed
mean, scaled by the reciprocal of the positive smoothing parameter. -/
theorem absLinearLogSumExp_hessian_quadraticForm_eq
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (x h : E) :
    inner ℝ (hessian (absLinearLogSumExp μ a) x h) h =
      (1 / (μ : ℝ)) *
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x -
        (1 / (μ : ℝ)) *
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ) := by
  have hcont : ContDiffAt ℝ 2 (absLinearLogSumExp μ a) x :=
    (absLinearLogSumExp_contDiff μ a).contDiffAt
  calc
    inner ℝ (hessian (absLinearLogSumExp μ a) x h) h
        = inner ℝ h (hessian (absLinearLogSumExp μ a) x h) := by
            rw [real_inner_comm]
    _ = secondDirectionalDerivative (absLinearLogSumExp μ a) x h := by
          symm
          exact secondDirectionalDerivative_eq_hessian_quadratic_form hcont
    _ = (1 / (μ : ℝ)) *
          ∑ i,
            ((inner ℝ (a i) h) ^ (2 : ℕ) / absLinearLogSumExpOmega μ a x) *
              absLinearLogSumExpPairWeight μ a i x -
        (1 / (μ : ℝ)) *
          (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ (2 : ℕ) :=
          absLinearLogSumExp_secondDirectionalDerivative_eq (μ := μ) (a := a) x h

omit [CompleteSpace E] in
/-- The square of the signed mean of the directional pairings is bounded by their second
moment with respect to the normalized symmetric exponential weights. -/
private theorem lambda_pairing_sq_le_weighted_second_moment
    (μ : {μ : ℝ // 0 < μ}) (a : ι → E) (hι : Nonempty ι) (x h : E) :
    (∑ i, absLinearLogSumExpLambda μ a i x * inner ℝ (a i) h) ^ 2 ≤
      ∑ i, (inner ℝ (a i) h ^ 2 / absLinearLogSumExpOmega μ a x) *
        absLinearLogSumExpPairWeight μ a i x := by
  let ω := absLinearLogSumExpOmega μ a x
  let pair (i : ι) := absLinearLogSumExpPairWeight μ a i x
  let b (i : ι) := inner ℝ (a i) h
  let w (i : ι) := pair i / ω
  have hω : 0 < ω := absLinearLogSumExpOmega_pos μ a (nonempty := hι) x
  have hw (i : ι) : 0 < w i := by
    apply div_pos _ hω
    exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hsum_w : ∑ i, w i = 1 := by
    calc
      ∑ i, w i = (∑ i, pair i) / ω := (Finset.sum_div _ _ _).symm
      _ = ω / ω := rfl
      _ = 1 := div_self hω.ne'
  have hterm (i : ι) : |absLinearLogSumExpLambda μ a i x * b i| ≤ w i * |b i| := by
    let t := inner ℝ (a i) x / (μ : ℝ)
    have hnum : |Real.exp t - Real.exp (-t)| ≤ Real.exp t + Real.exp (-t) := by
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]
    rw [abs_mul, absLinearLogSumExpLambda_eq, abs_div, abs_of_pos hω]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum hω.le) (abs_nonneg _)
  have hsum : |∑ i, absLinearLogSumExpLambda μ a i x * b i| ≤ ∑ i, w i * |b i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
  calc
    (∑ i, absLinearLogSumExpLambda μ a i x * b i) ^ 2 ≤ (∑ i, w i * |b i|) ^ 2 :=
      sq_le_sq.mpr (hsum.trans (le_abs_self _))
    _ = (∑ i, w i * |b i|) ^ 2 / ∑ i, w i := by rw [hsum_w, div_one]
    _ ≤ ∑ i, (w i * |b i|) ^ 2 / w i :=
      Finset.sq_sum_div_le_sum_sq_div Finset.univ _ (fun i _ ↦ hw i)
    _ = ∑ i, (b i ^ 2 / ω) * pair i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        (w i * |b i|) ^ 2 / w i = w i * b i ^ 2 := by
          rw [mul_pow, sq_abs]
          field_simp [(hw i).ne']
        _ = (b i ^ 2 / ω) * pair i := by
          change (pair i / ω) * b i ^ 2 = _
          ring

/-- The Hessian quadratic form of the symmetric log-sum-exp smoothing is nonnegative in every
direction. For a nonempty family it is a weighted variance scaled by the reciprocal of the
positive smoothing parameter, and for an empty family it vanishes. -/
theorem absLinearLogSumExp_hessian_quadraticForm_nonneg
    (a : ι → E) (μ : {μ : ℝ // 0 < μ}) (x h : E) :
    0 ≤ inner ℝ (hessian (absLinearLogSumExp μ a) x h) h := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [absLinearLogSumExp_eq_zero_of_isEmpty μ a hι, hessian_def, gradient_fun_const']
    simp
  · rw [absLinearLogSumExp_hessian_quadraticForm_eq]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (lambda_pairing_sq_le_weighted_second_moment μ a hι x h)
      (one_div_nonneg.mpr μ.property.le))

end Hessian

end FiniteFamily
