/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Sqrt
public import ReasLib.Analysis.Matrix.SquareZeroLyapunov
public import ReasLib.Optimization.DFP.Polar.Normalized.AngularScale
public import ReasLib.Optimization.DFP.Polar.TwoCycle.Rational
public import ReasLib.Optimization.DFP.Polar.FastContraction

/-!
# The equal-angle polar DFP reference cycle

The two unit-angle leading stages exchange a regular branch parametrized by the
diagonal coordinate. The prescribed feedback gives its restoring derivative,
and the transverse derivative at the initial state contracts in a Gram norm.
-/

public section
noncomputable section

open scoped Matrix

namespace DFP.Polar.EqualAngleCycle

open RationalCycle
open Normalized.AngularScale

/-- The gap between the ordered roots of the equal-angle reference cycle. -/
def separation (γ : ℝ) : ℝ := Real.sqrt (1 - 2 / γ)

/-- The prescribed gain evaluated at the beginning of an equal-angle two-step cycle. -/
def gain (γ : ℝ) : ℝ := 3 / (4 * γ * separation γ)

/-- The unconditional square-root formula for the feedback gain. -/
theorem gain_formula (γ : ℝ) : gain γ = 3 / (4 * γ * Real.sqrt (1 - 2 / γ)) := by
  rfl

/-- For `γ > 2`, the positive root gap lies in the regular domain of the unit-angle cycle. -/
theorem referenceDomain {γ : ℝ} (hγ : 2 < γ) : IsRegular 1 1 (separation γ) := by
  have hpos : 0 < γ := lt_trans zero_lt_two hγ
  have hquot : 2 / γ < 1 := (div_lt_one hpos).2 hγ
  have hsep : 0 < separation γ := Real.sqrt_pos.2 (sub_pos.2 hquot)
  have hsq : separation γ ^ 2 = 1 - 2 / γ := Real.sq_sqrt (sub_nonneg.2 hquot.le)
  have hdiv : 0 < 2 / γ := div_pos zero_lt_two hpos
  have he : 0 < 1 - separation γ := by
    nlinarith [sq_nonneg (separation γ - 1)]
  have heo : 1 - separation γ < 1 + separation γ := by
    linarith [hsep]
  exact IsRegular.ofPositiveGaps hsep he heo

/-- On the regular equal-angle branch, the rational family has diagonal `γ`
and the two roots `(1 ± separation γ) / 2` in decreasing order. -/
theorem referenceCoefficients {γ : ℝ} (hγ : 2 < γ) :
    RationalCycle.gamma 1 1 (separation γ) = γ ∧
    lambdaEven 1 1 (separation γ) = (1 + separation γ) / 2 ∧
    lambdaOdd 1 1 (separation γ) = (1 - separation γ) / 2 := by
  have hd := referenceDomain hγ
  have hpos : 0 < γ := lt_trans zero_lt_two hγ
  have hquot := (div_lt_one hpos).2 hγ
  have hsq : separation γ ^ 2 = 1 - 2 / γ := Real.sq_sqrt (sub_nonneg.2 hquot.le)
  field_simp [hpos.ne'] at hsq
  refine ⟨?_, ?_, ?_⟩
  · unfold RationalCycle.gamma
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero hd.nu_pos.ne' hd.even_gap_pos.ne')
      hd.odd_gap_pos.ne')).2
    linear_combination (separation γ) * hsq
  · unfold lambdaEven
    apply (div_eq_iff hd.difference_pos.ne').2
    ring
  · unfold lambdaOdd
    apply (div_eq_iff hd.difference_pos.ne').2
    ring

/-- At diagonal `9/4`, the even and odd states have the stated exact coordinates
and the prescribed gain is one. -/
theorem initialReferences :
    evenState 1 1 (separation (9/4)) = (9/4, 3/2, 2) ∧
    oddState 1 1 (separation (9/4)) = (9/4, 3/4, 5/4) ∧ gain (9/4) = 1 := by
  have hsep : separation (9/4) = 1/3 := by
    have hs : separation (9 / 4) ^ 2 = 1 - 2 / (9 / 4 : ℝ) := by
      apply Real.sq_sqrt
      norm_num
    have hg : (2 : ℝ) < 9/4 := by norm_num
    nlinarith [(referenceDomain hg).nu_pos]
  norm_num [gain, hsep, evenState, oddState, RationalCycle.gamma, lambdaEven, lambdaOdd]

/-- For `γ > 2`, the two unit-angle limiting stages exchange the even and odd reference states. -/
theorem referenceStages {γ : ℝ} (hγ : 2 < γ) :
    Normalized.leadingStage 1 (evenState 1 1 (separation γ)) = oddState 1 1 (separation γ) ∧
    Normalized.leadingStage 1 (oddState 1 1 (separation γ)) = evenState 1 1 (separation γ) :=
  ⟨evenToOdd (referenceDomain hγ), oddToEven (referenceDomain hγ)⟩

private theorem unitStage_first (x : ℝ × ℝ × ℝ) (ζ η : ℝ) :
    let Q := Normalized.slope x
    let w := η - ζ
    let σ := η - Q * w
    (stage 1 0 x ζ η).1 =
      x.1 + 2 * w * (x.1 * Q - x.2.1) / σ +
        w ^ 2 * ((x.1 * Q ^ 2 - 2 * x.2.1 * Q + x.2.2) / σ ^ 2 + 1 / σ) := by
  simp only [stage, mul_zero, Real.cos_zero, Real.sinc_zero, mul_one, div_one,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, sub_zero]
  let Q := Normalized.slope x
  let w := η - ζ
  have hdot : (![-Q, 1] : Fin 2 → ℝ) ⬝ᵥ ![w, η] = η - Q * w := by
    simp [dotProduct, Fin.sum_univ_two]
    ring
  change ((!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
    DFP.InverseUpdate.factoredHessianStep (RealSymmetric2.matrix x.1 x.2.1 x.2.2)
      ![-Q, 1] ![w, η] * (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose) 0 0 = _
  rw [DFP.InverseUpdate.factoredHessianStep_def, hdot]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, RealSymmetric2.matrix_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_ne_one, (by decide : (1 : Fin 2) ≠ 0),
    ite_true, ite_false, one_mul, mul_one, zero_mul, mul_zero, add_zero,
    div_eq_mul_inv, ← inv_pow]
  ring

private theorem unitStageFirstDeriv {X : ℝ → ℝ × ℝ × ℝ} {ζ η : ℝ → ℝ}
    {dA dζ dη : ℝ} (hX : DifferentiableAt ℝ X 0)
    (hA : HasDerivAt (fun s ↦ (X s).1) dA 0)
    (hζ : HasDerivAt ζ dζ 0) (hη : HasDerivAt η dη 0)
    (hζ0 : ζ 0 = 1) (hη0 : η 0 = 1) (hC : (X 0).2.1 ≠ 0) :
    HasDerivAt (fun s ↦ (stage 1 0 (X s) (ζ s) (η s)).1)
      (dA + 2 * (dη - dζ) * ((X 0).1 * Normalized.slope (X 0) - (X 0).2.1)) 0 := by
  let Q := fun s ↦ Normalized.slope (X s)
  let w := fun s ↦ η s - ζ s
  let σ := fun s ↦ η s - Q s * w s
  let U := fun s ↦ ((X s).1 * Q s - (X s).2.1) / σ s
  let V := fun s ↦ ((X s).1 * Q s ^ 2 - 2 * (X s).2.1 * Q s + (X s).2.2) /
    σ s ^ 2 + 1 / σ s
  have hw : HasDerivAt w (dη - dζ) 0 := hη.sub hζ
  have hw0 : w 0 = 0 := by simp [w, hζ0, hη0]
  have hσ0 : σ 0 = 1 := by simp [σ, hw0, hη0]
  have hσ_ne : σ 0 ≠ 0 := hσ0.trans_ne one_ne_zero
  have hζd := hζ.differentiableAt
  have hηd := hη.differentiableAt
  have hQ : DifferentiableAt ℝ Q 0 := by
    simp only [Q, Normalized.slope_def]
    fun_prop (disch := exact hC)
  have hwd := hw.differentiableAt
  have hσ : DifferentiableAt ℝ σ 0 := by
    dsimp only [σ]
    fun_prop
  have hU : DifferentiableAt ℝ U 0 := by
    dsimp only [U]
    fun_prop (disch := exact hσ_ne)
  have hV : DifferentiableAt ℝ V 0 := by
    dsimp only [V]
    fun_prop (disch := first | exact hσ_ne | exact pow_ne_zero _ hσ_ne)
  have hlin := (hw.const_mul 2).fun_mul hU.hasDerivAt
  have hquad := (hw.fun_pow 2).fun_mul hV.hasDerivAt
  have hEq : (fun s ↦ (stage 1 0 (X s) (ζ s) (η s)).1) =
      fun s ↦ (X s).1 + 2 * w s * U s + w s ^ 2 * V s := by
    funext s
    rw [unitStage_first]
    dsimp only [Q, w, σ, U, V]
    ring
  rw [hEq]
  simpa [hw0, hσ0, U, Q] using (hA.fun_add hlin).fun_add hquad

private theorem unitReturnFirst (g : ℝ → ℝ) (x : ℝ × ℝ × ℝ)
    (hC : x.2.1 ≠ 0) (hC' : (Normalized.leadingStage 1 x).2.1 ≠ 0) :
    HasDerivAt (fun s ↦ (cycleMap (2/3) 1 1 g 0 s x).1)
      (-(4/3) * x.1 + 2 * g x.1 *
        (((Normalized.leadingStage 1 x).1 * Normalized.slope (Normalized.leadingStage 1 x) -
          (Normalized.leadingStage 1 x).2.1) - (x.1 * Normalized.slope x - x.2.1))) 0 := by
  let m := fun s ↦ feedback g s x.1
  let Y := fun s ↦ stage 1 0 x 1 (m s)
  let Z := fun s ↦ stage 1 0 (Y s) (m s) 1
  have hm0 : m 0 = 1 := by simp [m, feedback]
  have hmInner : HasDerivAt (fun s : ℝ ↦ -s * g x.1) (-g x.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (g x.1))
  have hm : HasDerivAt m (-g x.1) 0 := by
    simpa [m, feedback, Function.comp_def] using
      (Real.hasDerivAt_exp 0).comp_of_eq 0 hmInner (by simp)
  have hY0 : Y 0 = Normalized.leadingStage 1 x := by simp [Y, hm0, stage_zero]
  have hZ0 : (Z 0).1 = x.1 := by
    simp [Z, hY0, hm0, stage_zero, Normalized.leadingStage_apply]
  have hmAnalytic : AnalyticAt ℝ m 0 := by
    unfold m feedback
    exact (analyticAt_id.neg.mul analyticAt_const).rexp'
  have hPath : AnalyticAt ℝ (fun s : ℝ ↦ ((0 : ℝ), x, (1 : ℝ), m s)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod hmAnalytic))
  have hY : DifferentiableAt ℝ Y 0 :=
    ((unitStage_analyticAt x hC).comp_of_eq hPath (by simp [hm0])).differentiableAt
  have hFirst := unitStageFirstDeriv (X := fun _ ↦ x) (differentiableAt_const x)
    (hasDerivAt_const 0 x.1) (hasDerivAt_const 0 1) hm rfl hm0 hC
  have hSecond := unitStageFirstDeriv hY hFirst hm (hasDerivAt_const 0 1)
    hm0 rfl (hY0.symm ▸ hC')
  have hArg : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hLog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) 1 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log one_ne_zero).comp_of_eq 0 hArg (by norm_num)
  have hρ : HasDerivAt (scaleRatio (2/3)) (-(2/3)) 0 := by
    unfold scaleRatio
    simpa only [Function.comp_def, Real.exp_zero, one_mul, mul_one] using
      (Real.hasDerivAt_exp 0).comp_of_eq 0 (hLog.const_mul (-(2/3))) (by simp)
  have h := (hρ.fun_pow 2).fun_mul hSecond
  change HasDerivAt (fun s ↦ scaleRatio (2/3) s ^ 2 * (Z s).1) _ 0 at h
  apply h.congr_deriv
  rw [show scaleRatio (2/3) 0 = 1 by simp [scaleRatio], hZ0, hY0]
  ring

/-- At zero angular scale the feedback-controlled cycle has inverse-index derivative
`-(4/3) * (γ - 9/4)` in its first coordinate along the regular even reference branch. -/
theorem restoringDerivative {γ : ℝ} (hγ : 2 < γ) :
    HasDerivAt (fun s ↦ (Normalized.AngularScale.cycleMap (2/3) 1 1 gain
      0 s (evenState 1 1 (separation γ))).1) (-(4/3) * (γ - 9/4)) 0 := by
  have hd := referenceDomain hγ
  have hdiag := (referenceCoefficients hγ).1
  have hpos : 0 < γ := lt_trans zero_lt_two hγ
  have he := gamma_mul_lambdaEven hd
  have ho := gamma_mul_lambdaOdd hd
  have hx : (evenState 1 1 (separation γ)).2.1 ≠ 0 := by
    simpa only [evenState, he] using one_div_ne_zero hd.even_gap_pos.ne'
  have hy : (oddState 1 1 (separation γ)).2.1 ≠ 0 := by
    simpa only [oddState, ho] using one_div_ne_zero hd.odd_gap_pos.ne'
  have hstage := (referenceStages hγ).1
  have h := unitReturnFirst gain (evenState 1 1 (separation γ)) hx
    (by simpa only [hstage] using hy)
  rw [hstage] at h
  have hterm (root e : ℝ) (he₀ : e ≠ 0) (hprod : γ * root = 1 / e) :
      γ * ((1 + γ * root ^ 2) / (γ * root)) - γ * root = γ * e := by
    rw [pow_two, ← mul_assoc, hprod]
    rw [div_div_eq_mul_div, div_one]
    calc
      γ * ((1 + 1 / e * root) * e) - 1 / e =
          γ * e + (γ * root - 1 / e) := by field_simp [he₀] <;> ring
      _ = γ * e := by rw [hprod, sub_self, add_zero]
  have hEven : (evenState 1 1 (separation γ)).1 *
      Normalized.slope (evenState 1 1 (separation γ)) -
      (evenState 1 1 (separation γ)).2.1 = γ * (1 - separation γ) := by
    simpa only [Normalized.slope_def, evenState, hdiag] using
      hterm _ _ hd.even_gap_pos.ne' (by simpa only [hdiag] using he)
  have hOdd : (oddState 1 1 (separation γ)).1 *
      Normalized.slope (oddState 1 1 (separation γ)) -
      (oddState 1 1 (separation γ)).2.1 = γ * (1 + separation γ) := by
    simpa only [Normalized.slope_def, oddState, hdiag] using
      hterm _ _ hd.odd_gap_pos.ne' (by simpa only [hdiag] using ho)
  apply h.congr_deriv
  rw [hEven, hOdd]
  simp only [evenState, hdiag, gain]
  field_simp [hpos.ne', hd.nu_pos.ne']
  ring

/-- The prescribed feedback gain is analytic throughout the open branch `γ > 2`. -/
theorem gain_analyticAt {γ : ℝ} (hγ : 2 < γ) : AnalyticAt ℝ gain γ := by
  have hpos : 0 < γ := lt_trans zero_lt_two hγ
  have hinside : 0 < 1 - 2 / γ := sub_pos.2 ((div_lt_one hpos).2 hγ)
  have hinner : AnalyticAt ℝ (fun x : ℝ ↦ 1 - 2 / x) γ :=
    analyticAt_const.sub (analyticAt_const.div analyticAt_id hpos.ne')
  have hsep : AnalyticAt ℝ separation γ := hinner.sqrt hinside.ne'
  have hfour : (4 : ℝ) ≠ 0 := by norm_num
  have hden := mul_ne_zero (mul_ne_zero hfour hpos.ne') (referenceDomain hγ).nu_pos.ne'
  exact analyticAt_const.div ((analyticAt_const.mul analyticAt_id).mul hsep) hden

/-- The equal-angle cycle map with the prescribed feedback is jointly analytic in signed
angular scale, inverse index, and matrix entries at zero scales and the initial even state. -/
theorem map_analyticAt :
    AnalyticAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      Normalized.AngularScale.cycleMap (2/3) 1 1 gain z.1.1 z.1.2 z.2)
      ((0, 0), (9/4, 3/2, 2)) := by
  apply Normalized.AngularScale.unitCycleMap_analyticAt
  · norm_num
  · norm_num [Normalized.leadingStage_apply]
  · apply gain_analyticAt
    norm_num

/-- The transverse Jacobian of the unit-angle limiting return map at the initial even state. -/
def jacobian : Matrix (Fin 2) (Fin 2) ℝ := !![6, -9/2; 8, -6]

/-- The ordered composition of the two unit leading fast stages has the displayed
Jacobian at the initial even transverse coordinates. -/
theorem transverseDerivative :
    HasFDerivAt (FastContraction.leadingFast 1 (9/4) ∘ FastContraction.leadingFast 1 (9/4))
      (FastContraction.matrixOperator jacobian) ![3/2, 2] := by
  have hc : (![3/2, 2] : Fin 2 → ℝ) 0 ≠ 0 := by norm_num
  have ho : FastContraction.leadingFast 1 (9/4) ![3/2, 2] 0 ≠ 0 := by
    norm_num [FastContraction.leadingFast_apply]
  have hFirst := FastContraction.hasFDerivAt_leadingFast 1 (9/4) ![3/2, 2] hc
  have hSecond := FastContraction.hasFDerivAt_leadingFast 1 (9/4) _ ho
  have heq : FastContraction.stageDerivative 1 (9/4)
        (FastContraction.leadingFast 1 (9/4) ![3/2, 2]) *
      FastContraction.stageDerivative 1 (9/4) ![3/2, 2] = jacobian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [jacobian, Matrix.mul_apply, Fin.sum_univ_two,
        FastContraction.stageDerivative_def, FastContraction.leadingFast_apply]
  rw [← heq, FastContraction.matrixOperator_mul]
  exact hSecond.comp _ hFirst

/-- The product of the two unit-stage Jacobians at the reference cycle squares to zero. -/
theorem jacobian_sq_zero : jacobian * jacobian = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian, Matrix.mul_apply, Fin.sum_univ_two]

/-- The reference transverse derivative strictly contracts all vectors in the Euclidean
Lyapunov norm of its Gram matrix by a common factor in `(0,1)`. -/
theorem referenceContraction :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin 2),
      Matrix.squareZeroLyapunovNorm jacobian
        ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) jacobian x) ≤
        k * Matrix.squareZeroLyapunovNorm jacobian x :=
  Matrix.exists_squareZeroLyapunovNorm_contraction jacobian jacobian_sq_zero

end DFP.Polar.EqualAngleCycle
