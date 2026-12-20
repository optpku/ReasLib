/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.PeriodicModes

/-!
# Comparing periodic `L²` and uniform norms

The `L^∞` norm of a continuous one-periodic complex function is the
supremum of its pointwise norm on `[0, 1]`. Every nonzero function has
positive `L²` norm bounded above by this supremum. Every pair
`0 < A ≤ B` is attained as the `L²` and `L^∞` norms of a continuous
one-periodic function, using finite combinations of Fourier modes.

## References

* Terence Tao, *Analysis II*, Section 5.2.
-/

@[expose] public section

/-- The `L^∞` norm on continuous, `1`-periodic complex-valued functions,
taken as the supremum of `‖f(x)‖` on the closed unit interval `[0,1]`. -/
noncomputable def periodicLInftyNorm
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  sSup (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖))

namespace PeriodicNorms

open PeriodicModes

/-- `0` belongs to the fundamental interval `[0,1]`. -/
private lemma zero_mem_unitInterval :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact Set.left_mem_Icc.mpr (by norm_num)

/-- The `L^∞`-range set is bounded above. -/
private lemma normRange_bddAbove
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    BddAbove (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖)) := by
  have hCompactImage :
      IsCompact ((fun x : ℝ => ‖f.1 x‖) '' Set.Icc (0 : ℝ) 1) := by
    refine (isCompact_Icc.image_of_continuousOn ?_)
    exact (f.2.1.norm).continuousOn
  have hRangeEq :
      Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖) =
        (fun x : ℝ => ‖f.1 x‖) '' Set.Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hRangeEq]
  exact hCompactImage.bddAbove

/-- The `L^∞`-range set is nonempty. -/
private lemma normRange_nonempty
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Set.Nonempty (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖)) := by
  refine ⟨‖f.1 0‖, ?_⟩
  exact ⟨⟨0, zero_mem_unitInterval⟩, rfl⟩

/-- A value of a continuous one-periodic function on the closed unit interval is bounded
by its `L^∞` norm. -/
lemma norm_le_lInfty (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖f.1 x‖ ≤ periodicLInftyNorm f :=
  le_csSup (normRange_bddAbove f) ⟨⟨x, hx⟩, rfl⟩

/-- A uniform bound for the norm of a continuous one-periodic function on the closed unit
interval bounds its `L^∞` norm. -/
lemma lInfty_le (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) {B : ℝ}
    (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ≤ B) : periodicLInftyNorm f ≤ B := by
  refine csSup_le (normRange_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  exact hB x x.2

/-- The periodic `L^∞` norm is nonnegative. -/
lemma lInfty_nonneg
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    0 ≤ periodicLInftyNorm f :=
  (norm_nonneg (f.1 0)).trans (norm_le_lInfty f 0 zero_mem_unitInterval)

/-- On the closed unit interval, the squared pointwise norm is bounded by the square
of the periodic `L^∞` norm. -/
private lemma normSq_le_lInfty_sq
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Complex.normSq (f.1 x) ≤ periodicLInftyNorm f ^ (2 : ℕ) := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_lInfty f x hx) 2

/-- The `L^2` norm of a continuous one-periodic function is bounded by its `L^∞` norm. -/
lemma l2_le_lInfty
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f ≤ periodicLInftyNorm f := by
  have hIntNormSq :
      IntervalIntegrable (fun x : ℝ => Complex.normSq (f.1 x)) MeasureTheory.volume 0 1 := by
    exact (Complex.continuous_normSq.comp f.2.1).intervalIntegrable 0 1
  have hIntConst :
      IntervalIntegrable (fun _ : ℝ => periodicLInftyNorm f ^ (2 : ℕ))
        MeasureTheory.volume 0 1 := by
    simpa using (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => periodicLInftyNorm f ^ (2 : ℕ))
        MeasureTheory.volume 0 1)
  have hIntegralLe :
      (∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x)) ≤
        (∫ x in (0 : ℝ)..1, periodicLInftyNorm f ^ (2 : ℕ)) := by
    refine intervalIntegral.integral_mono_on
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 1)
      (by norm_num) hIntNormSq hIntConst ?_
    intro x hx
    exact normSq_le_lInfty_sq f x hx
  have hIntegralConst :
      (∫ x in (0 : ℝ)..1, periodicLInftyNorm f ^ (2 : ℕ)) = periodicLInftyNorm f ^ (2 : ℕ) := by
    simpa using (intervalIntegral.integral_const (a := (0 : ℝ)) (b := 1)
      (c := periodicLInftyNorm f ^ (2 : ℕ)))
  have hReLe :
      (periodicInnerProduct f f).re ≤ periodicLInftyNorm f ^ (2 : ℕ) := by
    rw [periodicInnerProduct_re_eq_intervalIntegral_normSq f]
    calc
      (∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x))
          ≤ (∫ x in (0 : ℝ)..1, periodicLInftyNorm f ^ (2 : ℕ)) := hIntegralLe
      _ = periodicLInftyNorm f ^ (2 : ℕ) := hIntegralConst
  have hSqrtLe :
      Real.sqrt (periodicInnerProduct f f).re ≤ periodicLInftyNorm f := by
    exact (Real.sqrt_le_iff).2
      ⟨lInfty_nonneg f, hReLe⟩
  simpa [periodicL2Norm] using hSqrtLe

/-- Scaling `exp(2πix)` by `c` gives `L^∞` norm `‖c‖`. -/
private lemma lInfty_smul_first_mode
    (c : ℂ) :
    periodicLInftyNorm (smulPeriodicFunction c expTwoPiIPeriodicFunction) = ‖c‖ := by
  have hPoint (x : ℝ) : ‖(smulPeriodicFunction c expTwoPiIPeriodicFunction).1 x‖ = ‖c‖ := by
    have hExpNorm : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)
    rw [smulPeriodicFunction_apply, expTwoPiIPeriodicFunction_apply, norm_mul, hExpNorm, mul_one]
  refine le_antisymm (lInfty_le _ fun x _ => (hPoint x).le) ?_
  simpa only [hPoint 0] using
    norm_le_lInfty (smulPeriodicFunction c expTwoPiIPeriodicFunction) 0 zero_mem_unitInterval

/-- Each positive real number is both norms of a nonzero scalar multiple of the first mode. -/
private lemma exists_norms_on_diagonal
    (A : ℝ) (hA : 0 < A) :
    ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = A := by
  let f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
    smulPeriodicFunction (A : ℂ) expTwoPiIPeriodicFunction
  have hL2EqA : periodicL2Norm f = A := by
    change periodicL2Norm (smulPeriodicFunction (A : ℂ) expTwoPiIPeriodicFunction) = A
    rw [periodicL2Norm_smul, expTwoPiIPeriodicFunction_l2Norm_eq_one, mul_one,
      Complex.norm_of_nonneg hA.le]
  have hInftyEqA : periodicLInftyNorm f = A := by
    change periodicLInftyNorm (smulPeriodicFunction (A : ℂ) expTwoPiIPeriodicFunction) = A
    rw [lInfty_smul_first_mode, Complex.norm_of_nonneg hA.le]
  have hNonzero : f.1 ≠ 0 := by
    intro hZero
    have hL2Zero : periodicL2Norm f = 0 := (periodicL2Norm_eq_zero_iff f).2 hZero
    have hAZero : A = 0 := by
      rw [← hL2EqA]
      exact hL2Zero
    exact (ne_of_gt hA) hAZero
  refine ⟨f, hNonzero, hL2EqA, hInftyEqA⟩

/-- Choose `N,t` with
`t^2 + (1 - t)^2 / N = r` for any `0 < r < 1`. -/
private lemma exists_blend_parameters
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N = r := by
  rcases exists_nat_one_div_lt hr0 with ⟨N0, hN0⟩
  let N : ℕ := N0 + 1
  have hNge1 : 1 ≤ N := by
    dsimp [N]
    omega
  have hNpos_nat : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hNge1
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast hNpos_nat
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hInvNlt : (1 : ℝ) / N < r := by
    simpa [N, one_div, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hN0
  have hNrGtOne : (1 : ℝ) < (N : ℝ) * r := by
    have hmul : (N : ℝ) * ((1 : ℝ) / N) < (N : ℝ) * r :=
      mul_lt_mul_of_pos_left hInvNlt hNpos
    simpa [div_eq_mul_inv, hNne, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hRadicandPos : 0 < (N : ℝ) * (((N : ℝ) + 1) * r - 1) := by
    have hInnerPos : 0 < ((N : ℝ) + 1) * r - 1 := by
      calc
        0 < (N : ℝ) * r - 1 := sub_pos.mpr hNrGtOne
        _ < ((N : ℝ) + 1) * r - 1 := by
          nlinarith [hr0]
    exact mul_pos hNpos hInnerPos
  have hRadicandNonneg : 0 ≤ (N : ℝ) * (((N : ℝ) + 1) * r - 1) := le_of_lt hRadicandPos
  let s : ℝ := Real.sqrt ((N : ℝ) * (((N : ℝ) + 1) * r - 1))
  let t : ℝ := (1 + s) / ((N : ℝ) + 1)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by
    linarith
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (by linarith [Real.sqrt_nonneg ((N : ℝ) * (((N : ℝ) + 1) * r - 1))])
      (le_of_lt hN1pos)
  have hInnerLt : (((N : ℝ) + 1) * r - 1) < (N : ℝ) := by
    have hlt := mul_lt_mul_of_pos_left hr1 hN1pos
    linarith
  have hRadicandLt : (N : ℝ) * (((N : ℝ) + 1) * r - 1) < (N : ℝ) * (N : ℝ) := by
    exact mul_lt_mul_of_pos_left hInnerLt hNpos
  have hs_sq : s ^ (2 : ℕ) = (N : ℝ) * (((N : ℝ) + 1) * r - 1) := by
    dsimp [s]
    simpa using (Real.sq_sqrt hRadicandNonneg)
  have hs_le_N : s ≤ (N : ℝ) := by
    have hN_nonneg : 0 ≤ (N : ℝ) := le_of_lt hNpos
    have hs_sq_le : s ^ (2 : ℕ) ≤ (N : ℝ) ^ (2 : ℕ) := by
      nlinarith [hs_sq, hRadicandLt]
    have hs_abs_le : |s| ≤ (N : ℝ) := abs_le_of_sq_le_sq hs_sq_le hN_nonneg
    exact le_trans (le_abs_self s) hs_abs_le
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    have hnum_le : 1 + s ≤ (N : ℝ) + 1 := by
      linarith
    exact (div_le_iff₀ hN1pos).2 (by simpa using hnum_le)
  have hEq : t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N = r := by
    have hN1ne : ((N : ℝ) + 1) ≠ 0 := ne_of_gt hN1pos
    calc
      t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N =
          (s ^ (2 : ℕ) + N) / ((N : ℝ) * ((N : ℝ) + 1)) := by
        dsimp only [t]
        field_simp [hNne, hN1ne] <;> ring
      _ = r := by
        rw [hs_sq]
        field_simp [hNne, hN1ne] <;> ring
  exact ⟨N, hNge1, t, ht_nonneg, ht_le_one, hEq⟩

/-- The normalized average of the first `N` positive Fourier modes is orthogonal
to the constant mode, has squared `L^2` norm `1 / N` and `L^∞` norm one, and equals one
at zero when `1 ≤ N`. -/
lemma averageModes_profile (N : ℕ) (hN : 1 ≤ N) :
    periodicInnerProduct (mode 0) (averageModes N) = 0 ∧
      periodicL2Norm (averageModes N) ^ (2 : ℕ) = (1 : ℝ) / N ∧
      periodicLInftyNorm (averageModes N) = 1 ∧ (averageModes N).1 0 = 1 := by
  let g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
    averageModes N
  have hNpos_nat : 0 < N := Nat.succ_le_iff.mp hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNpos_nat
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hInvNonneg : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hNormInv : ‖((1 / (N : ℝ)) : ℂ)‖ = (1 / (N : ℝ)) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one] using
      Complex.norm_of_nonneg hInvNonneg
  have hInner : periodicInnerProduct (mode 0) g = 0 := by
    change periodicInnerProduct (mode 0) (averageModes N) = 0
    rw [averageModes_eq_smul, PeriodicL2.inner_smul_right, inner_mode_zero_sumModes, mul_zero]
  have hL2Sq : periodicL2Norm g ^ (2 : ℕ) = (1 : ℝ) / N := by
    calc
      periodicL2Norm g ^ (2 : ℕ)
          = periodicL2Norm
              (smulPeriodicFunction ((1 / (N : ℝ)) : ℂ) (sumModes N)) ^ (2 : ℕ) := by
                rfl
      _ = (‖((1 / (N : ℝ)) : ℂ)‖ * periodicL2Norm (sumModes N)) ^ (2 : ℕ) := by
            rw [periodicL2Norm_smul]
      _ = ‖((1 / (N : ℝ)) : ℂ)‖ ^ (2 : ℕ) * (periodicL2Norm (sumModes N)) ^ (2 : ℕ) := by ring
      _ = ((1 / (N : ℝ)) ^ (2 : ℕ)) * (N : ℝ) := by
            rw [hNormInv]
            rw [l2_sq_sumModes]
      _ = (1 : ℝ) / N := by
            field_simp [hNne]
  have hValue0 : g.1 (0 : ℝ) = 1 := by
    calc
      g.1 (0 : ℝ)
          = (((1 / (N : ℝ)) : ℂ) * (sumModes N).1 0) := by
              simp [g, averageModes, smulPeriodicFunction]
      _ = (((1 / (N : ℝ)) : ℂ) * (N : ℂ)) := by
            rw [sumModes_apply_zero]
      _ = 1 := by
            push_cast
            exact one_div_mul_cancel (by exact_mod_cast (Nat.ne_of_gt hNpos_nat))
  have hUpper : periodicLInftyNorm g ≤ 1 := by
    apply lInfty_le g
    intro x _
    have hPoint : ‖(sumModes N).1 x‖ ≤ (N : ℝ) :=
      norm_sumModes_apply_le N x
    calc
      ‖g.1 x‖
          = ‖(((1 / (N : ℝ)) : ℂ) * (sumModes N).1 x)‖ := by
              simp [g, averageModes, smulPeriodicFunction]
      _ = ‖((1 / (N : ℝ)) : ℂ)‖ * ‖(sumModes N).1 x‖ := by
            simpa using norm_mul (((1 / (N : ℝ)) : ℂ)) ((sumModes N).1 x)
      _ = (1 / (N : ℝ)) * ‖(sumModes N).1 x‖ := by
            rw [hNormInv]
      _ ≤ (1 / (N : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hPoint hInvNonneg
      _ = 1 := by field_simp [hNne]
  have hLower : (1 : ℝ) ≤ periodicLInftyNorm g := by
    simpa only [hValue0, norm_one] using norm_le_lInfty g 0 zero_mem_unitInterval
  have hInfty : periodicLInftyNorm g = 1 := le_antisymm hUpper hLower
  exact ⟨hInner, hL2Sq, hInfty, hValue0⟩

/-- For `1 ≤ N`, there exists a continuous one-periodic function orthogonal to the constant
mode with squared `L^2` norm `1 / N`, supremum norm one, and value one at zero. -/
private lemma exists_average_modes_profile
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      periodicInnerProduct (mode 0) g = 0 ∧
      periodicL2Norm g ^ (2 : ℕ) = (1 : ℝ) / N ∧
      periodicLInftyNorm g = 1 ∧ g.1 0 = 1 :=
  ⟨averageModes N, averageModes_profile N hN⟩

/-- For `1 ≤ N` and `0 ≤ t ≤ 1`, blending the constant mode and the normalized average
yields squared `L^2` norm `t^2 + (1 - t)^2 / N`, supremum norm one, and value one at zero. -/
private lemma exists_blend_profile
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      periodicLInftyNorm u = 1 ∧
      periodicL2Norm u ^ (2 : ℕ) = t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N ∧
      u.1 0 = 1 := by
  rcases exists_average_modes_profile N hN with
    ⟨g, hgOrth, hgL2Sq, hgInfty, hgZero⟩
  let u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
    addPeriodicFunction
      (smulPeriodicFunction (t : ℂ) (mode 0))
      (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)
  have hOneMinusNonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hInnerScaled :
      periodicInnerProduct
          (smulPeriodicFunction (t : ℂ) (mode 0))
          (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g) = 0 := by
    have hFirst :
        periodicInnerProduct
            (smulPeriodicFunction (t : ℂ) (mode 0))
            (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)
          = (t : ℂ) *
              periodicInnerProduct (mode 0)
                (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g) := by
      exact PeriodicL2.inner_smul_left (t : ℂ) (mode 0)
        (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)
    have hSecond :
        periodicInnerProduct (mode 0)
            (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)
          = star (((1 - t : ℝ) : ℂ)) * periodicInnerProduct (mode 0) g := by
      exact PeriodicL2.inner_smul_right ((1 - t : ℝ) : ℂ) (mode 0) g
    rw [hFirst, hSecond, hgOrth]
    simp
  have hL2Sq :
      periodicL2Norm u ^ (2 : ℕ) = t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N := by
    have hPyth := periodicL2Norm_pythagoras
      (smulPeriodicFunction (t : ℂ) (mode 0))
      (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)
      hInnerScaled
    have hNpos : (0 : ℝ) < N := by
      exact_mod_cast (Nat.succ_le_iff.mp hN)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hFirstSq :
        periodicL2Norm (smulPeriodicFunction (t : ℂ) (mode 0)) ^ (2 : ℕ)
          = t ^ (2 : ℕ) := by
      rw [periodicL2Norm_smul]
      have hModeL2 : periodicL2Norm (mode (0 : ℤ)) ^ (2 : ℕ) = (1 : ℝ) :=
        l2_sq_mode (0 : ℤ)
      rw [Complex.norm_of_nonneg ht0]
      nlinarith [hModeL2]
    have hSecondSq :
        periodicL2Norm (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g) ^ (2 : ℕ)
          = (1 - t) ^ (2 : ℕ) / N := by
      rw [periodicL2Norm_smul]
      rw [Complex.norm_of_nonneg hOneMinusNonneg]
      calc
        ((1 - t) * periodicL2Norm g) ^ (2 : ℕ)
            = (1 - t) ^ (2 : ℕ) * (periodicL2Norm g) ^ (2 : ℕ) := by ring
        _ = (1 - t) ^ (2 : ℕ) * ((1 : ℝ) / N) := by rw [hgL2Sq]
        _ = (1 - t) ^ (2 : ℕ) / N := by field_simp [hNne]
    calc
      periodicL2Norm u ^ (2 : ℕ)
          = periodicL2Norm
              (addPeriodicFunction
                (smulPeriodicFunction (t : ℂ) (mode 0))
                (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g)) ^ (2 : ℕ) := by rfl
      _ = periodicL2Norm (smulPeriodicFunction (t : ℂ) (mode 0)) ^ (2 : ℕ) +
            periodicL2Norm (smulPeriodicFunction ((1 - t : ℝ) : ℂ) g) ^ (2 : ℕ) := hPyth
      _ = t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N := by rw [hFirstSq, hSecondSq]
  have hUZero : u.1 0 = 1 := by
    have hModeZero : (mode 0).1 (0 : ℝ) = 1 := by
      simp [mode]
    simp [u, addPeriodicFunction, smulPeriodicFunction, hgZero, hModeZero]
  have hPointG (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖g.1 x‖ ≤ 1 := by
    simpa only [hgInfty] using norm_le_lInfty g x hx
  have hUpper : periodicLInftyNorm u ≤ 1 := by
    apply lInfty_le u
    intro x hx
    calc
      ‖u.1 x‖
          = ‖(t : ℂ) * (mode 0).1 x + ((1 - t : ℝ) : ℂ) * g.1 x‖ := by
              simp [u, addPeriodicFunction, smulPeriodicFunction]
      _ ≤ ‖(t : ℂ) * (mode 0).1 x‖ + ‖((1 - t : ℝ) : ℂ) * g.1 x‖ :=
            norm_add_le _ _
      _ = ‖(t : ℂ)‖ * ‖(mode 0).1 x‖ +
            ‖((1 - t : ℝ) : ℂ)‖ * ‖g.1 x‖ := by
              simp [norm_mul]
      _ = t * 1 + (1 - t) * ‖g.1 x‖ := by
            rw [Complex.norm_of_nonneg ht0, Complex.norm_of_nonneg hOneMinusNonneg, norm_mode_apply]
      _ ≤ t * 1 + (1 - t) * 1 := by
            have hMul : (1 - t) * ‖g.1 x‖ ≤ (1 - t) * 1 :=
              mul_le_mul_of_nonneg_left (hPointG x hx) hOneMinusNonneg
            simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hMul (t * 1)
      _ = 1 := by ring
  have hLower : (1 : ℝ) ≤ periodicLInftyNorm u := by
    simpa only [hUZero, norm_one] using norm_le_lInfty u 0 zero_mem_unitInterval
  have hInfty : periodicLInftyNorm u = 1 := le_antisymm hUpper hLower
  exact ⟨u, hInfty, hL2Sq, hUZero⟩

/-- Each strictly ordered positive pair is attained by scaling a blend of the constant
mode and a normalized positive-frequency sum. -/
private lemma exists_norms_of_lt
    (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = B := by
  have hB : 0 < B := lt_trans hA hAB
  let r : ℝ := (A / B) ^ (2 : ℕ)
  have hr0 : 0 < r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    have hAB_div : A / B < 1 := (div_lt_iff₀ hB).2 (by simpa using hAB)
    have hAB_div_nonneg : 0 ≤ A / B := by positivity
    dsimp [r]
    simpa using pow_lt_pow_left₀ hAB_div hAB_div_nonneg (by decide : (2 : ℕ) ≠ 0)
  rcases exists_blend_parameters r hr0 hr1 with
    ⟨N, hNge1, t, ht0, ht1, htEq⟩
  rcases exists_blend_profile N hNge1 t ht0 ht1 with
    ⟨u, huInfty, huL2Sq, huZero⟩
  let f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
    smulPeriodicFunction (B : ℂ) u
  have hUSq : periodicL2Norm u ^ (2 : ℕ) = (A / B) ^ (2 : ℕ) := by
    calc
      periodicL2Norm u ^ (2 : ℕ) = t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N := huL2Sq
      _ = r := htEq
      _ = (A / B) ^ (2 : ℕ) := rfl
  have hUNonneg : 0 ≤ periodicL2Norm u := by
    unfold periodicL2Norm
    exact Real.sqrt_nonneg _
  have hRatioPos : 0 < A / B := div_pos hA hB
  have hUEq : periodicL2Norm u = A / B := by
    have hSqEq : (periodicL2Norm u) ^ (2 : ℕ) = (A / B) ^ (2 : ℕ) := by
      simpa [pow_two] using hUSq
    have hSubMul : (periodicL2Norm u - A / B) * (periodicL2Norm u + A / B) = 0 := by
      nlinarith [hSqEq]
    have hSumNe : periodicL2Norm u + A / B ≠ 0 := by
      linarith [hUNonneg, hRatioPos]
    have hSubZero : periodicL2Norm u - A / B = 0 :=
      (mul_eq_zero.mp hSubMul).resolve_right hSumNe
    linarith
  have hL2EqA : periodicL2Norm f = A := by
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hB
    calc
      periodicL2Norm f
          = periodicL2Norm (smulPeriodicFunction (B : ℂ) u) := rfl
      _ = ‖(B : ℂ)‖ * periodicL2Norm u := by rw [periodicL2Norm_smul]
      _ = B * (A / B) := by
            rw [Complex.norm_of_nonneg hB.le]
            rw [hUEq]
      _ = A := by field_simp [hBne]
  have hPointU (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖u.1 x‖ ≤ 1 := by
    simpa only [huInfty] using norm_le_lInfty u x hx
  have hInftyUpper : periodicLInftyNorm f ≤ B := by
    apply lInfty_le f
    intro x hx
    calc
      ‖f.1 x‖
          = ‖(B : ℂ) * u.1 x‖ := by
              simp [f, smulPeriodicFunction]
      _ = ‖(B : ℂ)‖ * ‖u.1 x‖ := by
            simpa using norm_mul (B : ℂ) (u.1 x)
      _ = B * ‖u.1 x‖ := by
            rw [Complex.norm_of_nonneg hB.le]
      _ ≤ B * 1 := by
            exact mul_le_mul_of_nonneg_left (hPointU x hx) (le_of_lt hB)
      _ = B := by ring
  have hFNormZero : ‖f.1 (0 : ℝ)‖ = B := by
    calc
      ‖f.1 (0 : ℝ)‖
          = ‖(B : ℂ) * u.1 (0 : ℝ)‖ := by
              simp [f, smulPeriodicFunction]
      _ = ‖(B : ℂ)‖ * ‖u.1 (0 : ℝ)‖ := by
            simpa using norm_mul (B : ℂ) (u.1 (0 : ℝ))
      _ = B * ‖u.1 (0 : ℝ)‖ := by
            rw [Complex.norm_of_nonneg hB.le]
      _ = B := by simpa [huZero]
  have hInftyLower : B ≤ periodicLInftyNorm f := by
    simpa only [hFNormZero] using norm_le_lInfty f 0 zero_mem_unitInterval
  have hInftyEqB : periodicLInftyNorm f = B :=
    le_antisymm hInftyUpper hInftyLower
  have hNonzero : f.1 ≠ 0 := by
    intro hZero
    have hL2Zero : periodicL2Norm f = 0 := (periodicL2Norm_eq_zero_iff f).2 hZero
    linarith [hL2EqA, hA]
  exact ⟨f, hNonzero, hL2EqA, hInftyEqB⟩

/-- Every positive ordered pair `A ≤ B` occurs as the `L^2` and `L^∞` norms of
a nonzero continuous one-periodic complex function. -/
theorem exists_with_norms (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = B := by
  by_cases hEq : A = B
  · subst hEq
    exact exists_norms_on_diagonal A hA
  · have hLt : A < B := lt_of_le_of_ne hAB hEq
    exact exists_norms_of_lt A B hA hLt

/-- Nonzero continuous one-periodic complex functions have positive `L^2` norm bounded
by their `L^∞` norm, and every positive ordered pair of such norms is attained. -/
theorem l2_lInfty_bounds_and_attainment :
    (∀ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 →
        0 < periodicL2Norm f ∧ periodicL2Norm f ≤ periodicLInftyNorm f) ∧
      (∀ A B : ℝ, 0 < A → A ≤ B →
        ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
          f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = B) :=
  ⟨fun f hf => ⟨PeriodicL2.norm_pos_of_nonzero f hf, l2_le_lInfty f⟩, exists_with_norms⟩

end PeriodicNorms
