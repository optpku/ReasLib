/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Dynamics.BirkhoffSum.NormedSpace
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Notation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Birkhoff averages for irrational circle rotations

Under translation by an irrational angle on the unit additive circle, the
Birkhoff averages of a continuous complex-valued function converge in the
supremum norm to the constant given by its integral. For a continuous real-valued
function the module gives convergence to the integral at every starting point.

Translation acts on each Fourier character by a phase. The averages of the
nonzero modes vanish by a geometric-sum estimate, and uniform approximation by
trigonometric polynomials extends convergence to continuous functions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ProbabilityTheory

namespace UnitAddCircle

/-- Translating the `n`-th Fourier character by `α` multiplies it by
the phase at `α`. -/
private theorem fourier_translate_eq_mul {α : ℝ} (n : ℤ) (x : UnitAddCircle) :
    fourier (T := (1 : ℝ)) n (x + (α : UnitAddCircle)) =
      fourier (T := (1 : ℝ)) n (α : UnitAddCircle) * fourier (T := (1 : ℝ)) n x := by
  -- Proof comment: `fourier n` factors through `toCircle`, so it converts addition on the circle
  -- into multiplication on `ℂ`.
  rw [fourier_apply, fourier_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp [mul_comm]

/-- Every nonzero Fourier mode has zero mean on `UnitAddCircle`. -/
private theorem integral_fourier_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) n z ∂(volume : Measure UnitAddCircle) = 0 := by
  -- Proof comment: the zero-th Fourier coefficient of `fourier n` vanishes unless `n = 0`.
  have hCoeffZero : fourierCoeff (T := (1 : ℝ)) (fourier (T := (1 : ℝ)) n) 0 = 0 := by
    simpa [hn] using
      congrArg (fun φ : ℤ → ℂ => φ 0) (fourierCoeff_fourier (T := (1 : ℝ)) n)
  have hCoeff :
      ∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) n z ∂AddCircle.haarAddCircle = 0 := by
    simpa [fourierCoeff, fourier_zero] using hCoeffZero
  have hHaar :
      ∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) n z ∂AddCircle.haarAddCircle =
        ∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) n z := by
    simpa using AddCircle.integral_haarAddCircle (T := (1 : ℝ))
      (f := fourier (T := (1 : ℝ)) n)
  simpa using hHaar.symm.trans hCoeff

/-- An irrational rotation never gives the trivial phase on a nonzero
Fourier mode. -/
private theorem fourier_step_ne_one_of_irrational {α : ℝ} (hα : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    fourier (T := (1 : ℝ)) n (α : UnitAddCircle) ≠ 1 := by
  -- Proof comment: `fourier n (α) = 1` would force `(n : ℝ) * α` to be an integer, contradicting
  -- irrationality of `α`.
  intro hFourier
  have hExp : Complex.exp (((2 * Real.pi * Complex.I) * ((n : ℝ) * α))) = Complex.exp 0 := by
    simpa [fourier_coe_apply, mul_assoc, mul_left_comm, mul_comm] using hFourier
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hExp
  have hm' : ((n : ℝ) * α : ℂ) = m := by
    apply mul_right_cancel₀ Complex.two_pi_I_ne_zero
    simpa [Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using hm
  have hmul_irr : Irrational ((n : ℝ) * α) := (irrational_intCast_mul_iff).2 ⟨hn, hα⟩
  exact hmul_irr.ne_int m (by exact_mod_cast hm')

/-- Iterating precomposition by a self-map evaluates along the
corresponding orbit. -/
private theorem iterate_precompose_apply {τ : C(UnitAddCircle, UnitAddCircle)}
    (f : C(UnitAddCircle, ℂ)) :
    ∀ k : ℕ, ∀ x : UnitAddCircle, (((fun g : C(UnitAddCircle, ℂ) ↦ g.comp τ)^[k]) f) x =
      f ((τ^[k]) x)
  | 0, x => by
      -- Proof comment: the zeroth iterate is the identity on continuous maps.
      simp
  | k + 1, x => by
      -- Proof comment: one more precomposition step just appends one more iterate of `τ`.
      rw [Function.iterate_succ_apply', ContinuousMap.comp_apply]
      rw [iterate_precompose_apply (τ := τ) f k]
      simpa using congrArg f ((Function.Commute.self_iterate τ k).eq x).symm

/-- The function-space Birkhoff averages for precomposition by `τ`
evaluate to the usual scalar Birkhoff averages along the orbit of `τ`. -/
private theorem birkhoffAverage_precompose_apply {τ : C(UnitAddCircle, UnitAddCircle)}
    (f : C(UnitAddCircle, ℂ)) (n : ℕ) (x : UnitAddCircle) :
    birkhoffAverage ℂ (fun g : C(UnitAddCircle, ℂ) ↦ g.comp τ) id n f x =
      birkhoffAverage ℂ τ f n x := by
  -- Proof comment: after unfolding the two Birkhoff sums, both sides are the same finite orbit
  -- average, term by term.
  simp [birkhoffAverage, birkhoffSum, iterate_precompose_apply]

/-- After `k` right translations by `α`, a Fourier character is multiplied by the
`k`-th power of its value at `α`. -/
private theorem fourier_iterate_eq_pow_mul {α : ℝ} (n : ℤ) (x : UnitAddCircle) :
    ∀ k : ℕ,
      fourier (T := (1 : ℝ)) n (((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[k]) x) =
        fourier (T := (1 : ℝ)) n (α : UnitAddCircle) ^ k * fourier (T := (1 : ℝ)) n x
  | 0 => by
      -- Proof comment: the zeroth iterate contributes the trivial power `1`.
      simp
  | k + 1 => by
      -- Proof comment: one rotation step multiplies by the fixed phase at `α`, and the induction
      -- hypothesis accumulates the remaining powers.
      rw [Function.iterate_succ_apply', fourier_translate_eq_mul, fourier_iterate_eq_pow_mul n x k,
        pow_succ]
      ring

/-- The Cesàro averages of the powers of a complex number `ζ ≠ 1` with `‖ζ‖ ≤ 1`
converge to zero. -/
private theorem tendsto_geomAverage_zero_of_ne_one {ζ : ℂ} (hζ : ζ ≠ 1) (hζ_norm : ‖ζ‖ ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ)))
      atTop
      (𝓝 0) := by
  -- Proof comment: the geometric sum formula gives a uniform bound on the numerator, and dividing
  -- by `N` forces the average to vanish.
  refine squeeze_zero_norm (a := fun N : ℕ ↦ (2 * ‖(ζ - 1)⁻¹‖ : ℝ) / N) (fun N ↦ ?_) ?_
  · calc
      ‖((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))‖
          = ‖Finset.sum (Finset.range N) (fun i ↦ ζ ^ i)‖ / N := by
              simp [norm_div]
      _ ≤ (2 * ‖(ζ - 1)⁻¹‖) / N := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc
              ‖Finset.sum (Finset.range N) (fun i ↦ ζ ^ i)‖ = ‖(ζ ^ N - 1) / (ζ - 1)‖ := by
                rw [geom_sum_eq hζ N]
              _ = ‖ζ ^ N - 1‖ * ‖(ζ - 1)⁻¹‖ := by
                rw [div_eq_mul_inv, norm_mul]
              _ ≤ (‖ζ ^ N‖ + ‖(1 : ℂ)‖) * ‖(ζ - 1)⁻¹‖ := by
                gcongr
                exact norm_sub_le _ _
              _ ≤ 2 * ‖(ζ - 1)⁻¹‖ := by
                have hpow : ‖ζ ^ N‖ ≤ 1 := by
                  calc
                    ‖ζ ^ N‖ = ‖ζ‖ ^ N := by rw [norm_pow]
                    _ ≤ 1 ^ N := by
                      gcongr
                    _ = 1 := by simp
                have hone : ‖(1 : ℂ)‖ ≤ 1 := by simp
                have hsum : ‖ζ ^ N‖ + ‖(1 : ℂ)‖ ≤ 2 := by linarith
                exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
  · simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun N : ℕ ↦ (2 * ‖(ζ - 1)⁻¹‖ : ℝ) / N) atTop (𝓝 0))

/-- Birkhoff averaging for precomposition by a continuous self-map is additive
in the initial continuous map. -/
private theorem birkhoffAverage_precompose_add {τ : C(UnitAddCircle, UnitAddCircle)}
    (f g : C(UnitAddCircle, ℂ)) :
    ∀ n : ℕ,
      birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id n (f + g) =
        birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id n f +
          birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id n g
  | n => by
      -- Proof comment: every iterate of the precomposition operator preserves addition, so the
      -- whole Birkhoff sum splits termwise.
      have hIterAdd :
          ∀ i : ℕ,
            ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[i]) (f + g) =
              ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[i]) f +
                ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[i]) g := by
        intro i
        induction i with
        | zero =>
            rfl
        | succ i ih =>
            ext x
            simp [Function.iterate_succ_apply', ih]
      rw [birkhoffAverage, birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum, birkhoffSum]
      simp [smul_add, Finset.sum_add_distrib, hIterAdd]

/-- Birkhoff averaging for precomposition by a continuous self-map commutes with
complex scalar multiplication of the initial continuous map. -/
private theorem birkhoffAverage_precompose_smul {τ : C(UnitAddCircle, UnitAddCircle)} (c : ℂ)
    (f : C(UnitAddCircle, ℂ)) :
    ∀ n : ℕ,
      birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id n (c • f) =
        c • birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id n f
  | n => by
      -- Proof comment: precomposition commutes with scalar multiplication, so the Birkhoff sum
      -- factors out the scalar.
      have hIterSmul :
          ∀ i : ℕ,
            ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[i]) (c • f) =
              c • ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[i]) f := by
        intro i
        induction i with
        | zero =>
            rfl
        | succ i ih =>
            ext x
            simp [Function.iterate_succ_apply', ih]
      rw [birkhoffAverage, birkhoffAverage, birkhoffSum, birkhoffSum]
      simpa [Finset.smul_sum, hIterSmul, smul_smul, mul_comm, mul_left_comm, mul_assoc]

/-- For an irrational right translation of the unit circle, the Birkhoff averages
of each Fourier mode converge in the continuous-map norm to its constant mean. -/
private theorem tendsto_birkhoffAverage_fourier {α : ℝ}
    (hα : Irrational α) (n : ℤ) :
    Tendsto
      (fun N : ℕ ↦
        birkhoffAverage ℂ
          (fun f : C(UnitAddCircle, ℂ) ↦
            f.comp ⟨fun y : UnitAddCircle ↦ y + (α : UnitAddCircle), by fun_prop⟩)
          id N (fourier (T := (1 : ℝ)) n))
      atTop
      (𝓝
        (ContinuousMap.const UnitAddCircle
          ((volume : Measure UnitAddCircle)[fun z ↦ fourier (T := (1 : ℝ)) n z]))) := by
  let τ :
      C(UnitAddCircle, UnitAddCircle) :=
    ⟨fun y : UnitAddCircle ↦ y + (α : UnitAddCircle), by fun_prop⟩
  by_cases hn : n = 0
  · -- Proof comment: the zero Fourier mode is the constant function `1`, so every Birkhoff
    -- average is already equal to the mean.
    subst hn
    have hfixed :
        Function.IsFixedPt (fun f : C(UnitAddCircle, ℂ) ↦ f.comp τ) (1 : C(UnitAddCircle, ℂ)) := by
      ext x
      simp [τ]
    have hmean :
        (ContinuousMap.const UnitAddCircle
          ((volume : Measure UnitAddCircle)[fun z ↦ fourier (T := (1 : ℝ)) 0 z])) =
          (1 : C(UnitAddCircle, ℂ)) := by
      ext x
      change (∫ z : UnitAddCircle, fourier (T := (1 : ℝ)) 0 z) = 1
      simp only [fourier_zero, integral_const, Measure.real_def, UnitAddCircle.measure_univ,
        ENNReal.toReal_one, one_smul]
    have hFormula :
        ∀ N : ℕ,
          birkhoffAverage ℂ (fun f : C(UnitAddCircle, ℂ) ↦ f.comp τ) id N
              (fourier (T := (1 : ℝ)) 0) =
            birkhoffAverage ℂ (fun f : C(UnitAddCircle, ℂ) ↦ f.comp τ) id N (1 : C(UnitAddCircle, ℂ)) := by
      intro N
      have hFourierZero : fourier (T := (1 : ℝ)) 0 = (1 : C(UnitAddCircle, ℂ)) := by
        ext x
        simp [fourier_zero]
      simpa [hFourierZero]
    exact (tendsto_congr' (Filter.Eventually.of_forall hFormula)).2 <| by
      rw [hmean]
      exact hfixed.tendsto_birkhoffAverage ℂ id
  · -- Proof comment: the nonzero modes reduce to a scalar geometric average times the fixed mode.
    let ζ : ℂ := fourier (T := (1 : ℝ)) n (α : UnitAddCircle)
    have hζ : ζ ≠ 1 := fourier_step_ne_one_of_irrational hα hn
    have hζ_norm : ‖ζ‖ ≤ 1 := by
      rw [show ζ = Complex.exp (((2 * Real.pi * Complex.I) * ((n : ℝ) * α))) by
          simp [ζ, fourier_coe_apply, mul_assoc, mul_left_comm, mul_comm]]
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ((n : ℝ) * α))).le
    have hFormula :
        ∀ N : ℕ,
          birkhoffAverage ℂ (fun f : C(UnitAddCircle, ℂ) ↦ f.comp τ) id N (fourier (T := (1 : ℝ)) n) =
            (((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))) •
              fourier (T := (1 : ℝ)) n := by
      intro N
      ext x
      rw [birkhoffAverage_precompose_apply (τ := τ) (f := fourier (T := (1 : ℝ)) n) N x, birkhoffAverage,
        birkhoffSum, smul_eq_mul]
      calc
        (N : ℂ)⁻¹ *
            Finset.sum (Finset.range N)
              (fun i ↦ fourier (T := (1 : ℝ)) n (((fun y : UnitAddCircle ↦ y + (α : UnitAddCircle))^[i]) x))
            =
          (N : ℂ)⁻¹ * Finset.sum (Finset.range N) (fun i ↦ ζ ^ i * fourier (T := (1 : ℝ)) n x) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i hi
              simpa [ζ] using fourier_iterate_eq_pow_mul (α := α) n x i
        _ = (N : ℂ)⁻¹ * ((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) * fourier (T := (1 : ℝ)) n x) := by
              rw [Finset.sum_mul]
        _ = (((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))) * fourier (T := (1 : ℝ)) n x := by
              rw [div_eq_mul_inv]
              ring
        _ = ((((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))) •
              fourier (T := (1 : ℝ)) n) x := by
              simp [smul_eq_mul]
    have hZero :
        Tendsto
          (fun N : ℕ ↦
            (((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))) • fourier (T := (1 : ℝ)) n)
          atTop (𝓝 (0 : C(UnitAddCircle, ℂ))) := by
      simpa using
        (tendsto_geomAverage_zero_of_ne_one hζ hζ_norm).smul_const (fourier (T := (1 : ℝ)) n)
    have hmean_zero :
        ContinuousMap.const UnitAddCircle
          ((volume : Measure UnitAddCircle)[fun z ↦ fourier (T := (1 : ℝ)) n z]) = 0 := by
      have hIntegral : ((volume : Measure UnitAddCircle)[fun z ↦ fourier (T := (1 : ℝ)) n z]) = 0 :=
        integral_fourier_eq_zero hn
      ext x
      simpa using hIntegral
    have hZero' :
        Tendsto
          (fun N : ℕ ↦
            (((Finset.sum (Finset.range N) fun i ↦ ζ ^ i) / (N : ℂ))) • fourier (T := (1 : ℝ)) n)
          atTop
          (𝓝
            (ContinuousMap.const UnitAddCircle
              ((volume : Measure UnitAddCircle)[fun z ↦ fourier (T := (1 : ℝ)) n z]))) := by
      exact hmean_zero ▸ hZero
    exact (tendsto_congr' (Filter.Eventually.of_forall hFormula)).2 hZero'

/-- For an irrational right translation of the unit circle, the Birkhoff averages
of a continuous complex-valued function converge in the supremum norm to the constant
function given by its integral against volume. -/
theorem tendsto_birkhoffAverage_rotation_complex {α : ℝ}
    (hα : Irrational α) (f : C(UnitAddCircle, ℂ)) :
    Tendsto
      (fun N : ℕ ↦
        birkhoffAverage ℂ
          (fun h : C(UnitAddCircle, ℂ) ↦
            h.comp ⟨fun y : UnitAddCircle ↦ y + (α : UnitAddCircle), by fun_prop⟩)
          id N f)
      atTop
      (𝓝
        (ContinuousMap.const UnitAddCircle
          ((volume : Measure UnitAddCircle)[fun z ↦ f z]))) := by
  let τ :
      C(UnitAddCircle, UnitAddCircle) :=
    ⟨fun y : UnitAddCircle ↦ y + (α : UnitAddCircle), by fun_prop⟩
  let mean : C(UnitAddCircle, ℂ) → ℂ :=
    fun g ↦ (volume : Measure UnitAddCircle)[fun z ↦ g z]
  let limitMap : C(UnitAddCircle, ℂ) → C(UnitAddCircle, ℂ) :=
    fun g ↦ ContinuousMap.const UnitAddCircle (mean g)
  let good : Submodule ℂ C(UnitAddCircle, ℂ) := {
    carrier := {g | Tendsto (fun N : ℕ ↦ birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦
        h.comp τ) id N g) atTop (𝓝 (limitMap g))}
    zero_mem' := by
      -- Proof comment: the zero function stays zero under every iterate.
      have hbirkhoff_zero :
          ∀ N : ℕ,
            birkhoffAverage ℂ (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) id N
              (0 : C(UnitAddCircle, ℂ)) = 0 := by
        have hIterZero :
            ∀ k : ℕ, ((fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ)^[k]) (0 : C(UnitAddCircle, ℂ)) = 0 := by
          intro k
          induction k with
          | zero =>
              rfl
          | succ k ih =>
              simpa [Function.iterate_succ_apply', ih]
        intro N
        rw [birkhoffAverage, birkhoffSum]
        by_cases hN : N = 0
        · simp [hN]
        · simp [hIterZero, hN]
      have hlimit_zero : limitMap 0 = 0 := by
        ext x
        simp [limitMap, mean]
      exact (tendsto_congr' (Filter.Eventually.of_forall hbirkhoff_zero)).2 <| by
        simpa [hlimit_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : C(UnitAddCircle, ℂ))) atTop (𝓝 0))
    add_mem' := by
      intro g h hg hh
      -- Proof comment: linearity in the initial condition lets us add convergent Birkhoff
      -- averages and the corresponding means.
      let gB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact g
      let hB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact h
      have hg_int : Integrable gB (volume : Measure UnitAddCircle) := gB.integrable (μ := volume)
      have hh_int : Integrable hB (volume : Measure UnitAddCircle) := hB.integrable (μ := volume)
      have hlimit_add : limitMap (g + h) = limitMap g + limitMap h := by
        ext x
        change mean (g + h) = mean g + mean h
        simpa [mean, gB, hB, BoundedContinuousFunction.mkOfCompact_apply] using
          integral_add hg_int hh_int
      simpa [hlimit_add, birkhoffAverage_precompose_add] using hg.add hh
    smul_mem' := by
      intro c g hg
      -- Proof comment: scalar multiplication commutes both with the rotation operator and with the
      -- mean functional.
      have hlimit_smul : limitMap (c • g) = c • limitMap g := by
        ext x
        change mean (c • g) = c • mean g
        simpa [mean] using MeasureTheory.integral_const_mul c (fun z : UnitAddCircle ↦ g z)
      simpa [hlimit_smul, birkhoffAverage_precompose_smul] using hg.const_smul c }
  have hτ_lipschitz :
      LipschitzWith 1 (fun h : C(UnitAddCircle, ℂ) ↦ h.comp τ) := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro g h
    rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro x
    simpa using (ContinuousMap.dist_apply_le_dist (f := g) (g := h) (x := τ x))
  have hmean_lipschitz : LipschitzWith 1 mean := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro g h
    let gB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact g
    let hB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact h
    let diffB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact (g - h)
    have hg_int : Integrable gB (volume : Measure UnitAddCircle) := gB.integrable (μ := volume)
    have hh_int : Integrable hB (volume : Measure UnitAddCircle) := hB.integrable (μ := volume)
    calc
      dist (mean g) (mean h) = ‖mean g - mean h‖ := by
        rw [dist_eq_norm]
      _ = ‖∫ z, diffB z ∂(volume : Measure UnitAddCircle)‖ := by
        have hsub :
            mean g - mean h = ∫ z, diffB z ∂(volume : Measure UnitAddCircle) := by
          simpa [mean, diffB, gB, hB, BoundedContinuousFunction.mkOfCompact_apply] using
            (integral_sub hg_int hh_int).symm
        rw [hsub]
      _ ≤ ‖diffB‖ := by
        simpa [Measure.real_def, UnitAddCircle.measure_univ] using
          (BoundedContinuousFunction.norm_integral_le_mul_norm
            (μ := (volume : Measure UnitAddCircle)) diffB)
      _ = dist g h := by
        simpa [diffB, dist_eq_norm] using
          (BoundedContinuousFunction.norm_mkOfCompact (g - h))
      _ ≤ 1 * dist g h := by
        simpa
  have hlimit_cont : Continuous limitMap := by
    -- Proof comment: the limit function is the continuous constant-function embedding applied to
    -- the continuous mean functional.
    simpa [limitMap] using!
      (ContinuousMap.continuous_const' : Continuous fun c : ℂ ↦ ContinuousMap.const UnitAddCircle c).comp
        hmean_lipschitz.continuous
  have hgood_closed : IsClosed (good : Set C(UnitAddCircle, ℂ)) := by
    -- Proof comment: the general closedness theorem applies in the ambient function space.
    simpa [good, limitMap] using
      (isClosed_setOfPred_tendsto_birkhoffAverage ℂ hτ_lipschitz uniformContinuous_id hlimit_cont)
  have hspan :
      Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ)))) ≤ good := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    exact tendsto_birkhoffAverage_fourier hα n
  have hgood_top : good = ⊤ := by
    apply top_unique
    have hclosure :
        (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure ≤ good :=
      Submodule.topologicalClosure_minimal _ hspan hgood_closed
    have hspan_top :
        (Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure = ⊤ :=
      span_fourier_closure_eq_top (T := (1 : ℝ))
    simpa [hspan_top] using hclosure
  have hf_good : f ∈ good := by
    simpa [hgood_top] using (show f ∈ (⊤ : Submodule ℂ C(UnitAddCircle, ℂ)) by simp)
  -- Proof comment: the closed-submodule argument gives the desired norm convergence directly in the
  -- ambient continuous-function space.
  simpa [good, limitMap] using hf_good

/-- For an irrational right translation of the unit circle, the Birkhoff averages
of a continuous real-valued function converge at every starting point to its volume integral. -/
theorem tendsto_birkhoffAverage_rotation {α : ℝ}
    (hα : Irrational α) {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    ∀ x : UnitAddCircle,
      Tendsto
        (birkhoffAverage ℝ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) f · x)
        atTop
        (𝓝 ((volume : Measure UnitAddCircle)[f])) := by
  let fC : C(UnitAddCircle, ℂ) := ⟨fun z ↦ Complex.ofReal (f z), Complex.continuous_ofReal.comp hf⟩
  have hComplex := tendsto_birkhoffAverage_rotation_complex hα fC
  intro x
  -- Proof comment: apply the complex-valued convergence theorem to `Complex.ofReal ∘ f`, then
  -- take real parts to return to the original real-valued observable.
  have hComplexAt :
      Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℂ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) fC N x)
        atTop
        (𝓝 ((volume : Measure UnitAddCircle)[fun z ↦ fC z])) := by
    have hEval :
        Tendsto
          (fun N : ℕ ↦
            (birkhoffAverage ℂ
              (fun h : C(UnitAddCircle, ℂ) ↦
                h.comp ⟨fun y : UnitAddCircle ↦ y + (α : UnitAddCircle), by fun_prop⟩)
              id N fC) x)
          atTop
          (𝓝
            ((ContinuousMap.const UnitAddCircle
                ((volume : Measure UnitAddCircle)[fun z ↦ fC z])) x)) := by
      exact (((ContinuousMap.evalCLM ℂ x).continuous.tendsto _).comp hComplex)
    simpa [ContinuousMap.const_apply, birkhoffAverage_precompose_apply] using hEval
  have hRe :
      Tendsto
        (fun N : ℕ ↦
          Complex.re (birkhoffAverage ℂ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) fC N x))
        atTop
        (𝓝 (Complex.re ((volume : Measure UnitAddCircle)[fun z ↦ fC z]))) := by
    exact (Complex.continuous_re.tendsto _).comp hComplexAt
  have hMap :
      ∀ N : ℕ,
        Complex.re (birkhoffAverage ℂ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) fC N x) =
          birkhoffAverage ℝ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) f N x := by
    intro N
    simpa [fC, Function.comp_def] using
      (map_birkhoffAverage ℂ ℝ Complex.reAddGroupHom
        (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) (fun z ↦ fC z) N x)
  have hMeanRe :
      Complex.re ((volume : Measure UnitAddCircle)[fun z ↦ fC z]) =
        (volume : Measure UnitAddCircle)[f] := by
    let fB : BoundedContinuousFunction UnitAddCircle ℂ := BoundedContinuousFunction.mkOfCompact fC
    have hfC_int : Integrable (fun z : UnitAddCircle ↦ fC z) (volume : Measure UnitAddCircle) := by
      change Integrable fB (volume : Measure UnitAddCircle)
      exact fB.integrable (μ := volume)
    simpa [fC] using (integral_re (μ := (volume : Measure UnitAddCircle)) hfC_int).symm
  have hReal :
      Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℝ (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) f N x)
        atTop
        (𝓝 (Complex.re ((volume : Measure UnitAddCircle)[fun z ↦ fC z]))) := by
    exact (tendsto_congr' (Filter.Eventually.of_forall fun N ↦ (hMap N).symm)).2 hRe
  simpa [hMeanRe] using hReal

end UnitAddCircle
