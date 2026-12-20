/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.ENNReal.Holder
public import ReasLib.Analysis.Normed.Dual
public import ReasLib.Analysis.Convex.SupportFunction
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dual norms of finite ℓᵖ spaces

The dot product with a coefficient vector defines a linear functional on finite real
ℓᵖ space. For `1 ≤ p`, its dual norm, the supremum of the pairing over the closed
unit ball, and the ball's support function all give the conjugate ℓᑫ norm. The
formulas include the exchange of ℓ¹ and ℓ∞ at the endpoints. Coordinate sign
vectors realize the ℓ¹ value in the ℓ∞ unit ball.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 1, 2, and 10.
-/

@[expose] public section

open Matrix
open SupportFunction
open Metric
open WithLp (linearEquiv ofLp toLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι] {p q : ENNReal}

/-- The coordinate-pairing functional on `WithLp p (ι → ℝ)` associated to `y`. -/
def lpPairingDual (p : ENNReal) (y : ι → ℝ) : Module.Dual ℝ (WithLp p (ι → ℝ)) :=
  ((dotProductBilin ℝ ℝ).flip y).comp (linearEquiv p ℝ (ι → ℝ)).toLinearMap

/-- Evaluating `lpPairingDual p y` on `x` recovers the coordinate dot product. -/
@[simp] theorem lpPairingDual_apply (y : ι → ℝ) (x : WithLp p (ι → ℝ)) :
    lpPairingDual p y x = dotProduct (ofLp x) y :=
  rfl

/-- Multiplying a real number by its sign recovers its absolute
value. -/
private theorem real_sign_mul_eq_abs (t : ℝ) : Real.sign t * t = |t| := by
  -- Split by the sign of `t` and rewrite the absolute value in each branch.
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos, abs_of_pos hpos]

/-- Every real sign has absolute value at most `1`. -/
private theorem abs_sign_le_one (t : ℝ) : |Real.sign t| ≤ 1 := by
  -- The sign function only takes the values `-1`, `0`, and `1`.
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · simp [Real.sign_of_neg hneg]
  · simp
  · simp [Real.sign_of_pos hpos]

/-- For a finite index type, a maximizing coordinate realizes the supremum of coordinate norms. -/
theorem finite_sup_nnnorm_eq_of_maximizer
    (a : ι → ℝ) (i : ι) (hmax : ∀ j : ι, |a j| ≤ |a i|) :
    Finset.univ.sup (fun j : ι ↦ ‖a j‖₊) = ‖a i‖₊ := by
  refine le_antisymm ?_
    (@Finset.le_sup NNReal ι inferInstance inferInstance Finset.univ
      (fun j : ι ↦ ‖a j‖₊) i (Finset.mem_univ i))
  refine Finset.sup_le ?_
  intro j hj
  exact_mod_cast hmax j

/-- A coordinate attaining the maximum absolute value realizes the `ℓ∞` norm. -/
theorem linf_norm_eq_abs_of_coordinate_maximizer
    (a : ι → ℝ) (i : ι) (hmax : ∀ j : ι, |a j| ≤ |a i|) :
    ‖toLp (⊤ : ENNReal) a‖ = |a i| := by
  -- Rewrite the `ℓ∞` norm as the finite supremum of coordinate norms and plug in the maximizer.
  rw [PiLp.norm_toLp, Pi.norm_def]
  have hsup : Finset.univ.sup (fun j : ι ↦ ‖a j‖₊) = ‖a i‖₊ := by
    refine le_antisymm ?_
      (@Finset.le_sup NNReal ι inferInstance inferInstance Finset.univ
        (fun j : ι ↦ ‖a j‖₊) i (Finset.mem_univ i))
    refine Finset.sup_le fun j hj ↦ ?_
    exact_mod_cast hmax j
  rw [hsup]
  simp [Real.norm_eq_abs]

section

variable [Fact (1 ≤ p)]

/-- Transporting the closed ball through `ofLp` identifies the image of
`lpPairingDual p y` with the coordinate unit-ball image. -/
private theorem lpPairingDualClosedBallImage_eq_coordinateUnitImage (y : ι → ℝ) :
    (lpPairingDual p y) '' Metric.closedBall (0 : WithLp p (ι → ℝ)) 1 =
      (fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1} := by
  -- Move each witness back and forth across the `WithLp`/coordinate equivalence.
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ofLp x, ?_, ?_⟩
    · simpa [mem_closedBall_zero_iff] using hx
    · simp [lpPairingDual_apply]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toLp p x, ?_, ?_⟩
    · simpa [mem_closedBall_zero_iff] using hx
    · simp [lpPairingDual_apply]

/-- For `1 ≤ p`, the dual norm of the coordinate-pairing functional is the `sSup`
of the coordinate pairing over the closed `ℓp` unit ball. -/
theorem unit_lp_pairing_sSup_eq_dualNorm (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      dualNorm (lpPairingDual p y) := by
  -- Rewrite to the closed-ball image of the functional.
  have hgreatest :
      IsGreatest ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1})
        (dualNorm (lpPairingDual p y)) := by
    rw [← lpPairingDualClosedBallImage_eq_coordinateUnitImage (p := p) (y := y)]
    simpa using dualNorm_isGreatest_on_closedBall (lpPairingDual p y)
  exact hgreatest.csSup_eq

/-- In the `(1, ∞)` endpoint case, the coordinate pairing functional
has dual norm equal to the `ℓ∞` norm of its coefficient vector. -/
private theorem dualNorm_lpPairingDual_one_eq_linf (y : ι → ℝ) :
    dualNorm (lpPairingDual (1 : ENNReal) y) = ‖toLp (⊤ : ENNReal) y‖ := by
  classical
  let T := LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) y)
  have hupper : ‖T‖ ≤ ‖toLp (⊤ : ENNReal) y‖ := by
    -- Bound each coordinate by the `ℓ∞` norm of `y` and sum the `ℓ₁` coordinates of `x`.
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) ?_
    intro x
    calc
      ‖T x‖ = ‖dotProduct (ofLp x) y‖ := by
        simp [T, lpPairingDual_apply]
      _ ≤ ∑ i, ‖ofLp x i * y i‖ := by
        simpa [dotProduct] using norm_sum_le Finset.univ (fun i : ι ↦ ofLp x i * y i)
      _ = ∑ i, ‖ofLp x i‖ * ‖y i‖ := by
        simp [norm_mul]
      _ ≤ ∑ i, ‖ofLp x i‖ * ‖toLp (⊤ : ENNReal) y‖ := by
        refine Finset.sum_le_sum ?_
        intro i hi
        gcongr
        simpa using (PiLp.norm_apply_le (toLp (⊤ : ENNReal) y) i)
      _ = ∑ i, ‖toLp (⊤ : ENNReal) y‖ * ‖ofLp x i‖ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [mul_comm]
      _ = ‖toLp (⊤ : ENNReal) y‖ * ∑ i, ‖ofLp x i‖ := by
        rw [Finset.mul_sum]
      _ = ‖toLp (⊤ : ENNReal) y‖ * ‖x‖ := by
        rw [PiLp.norm_eq_of_L1]
  cases isEmpty_or_nonempty ι with
  | inr hι =>
    obtain ⟨i, hmax⟩ := Finite.exists_max (fun j : ι ↦ |y j|)
    have hunit :
        ‖toLp (1 : ENNReal) (Pi.single i (Real.sign (y i)) : ι → ℝ)‖ ≤ 1 := by
      -- The signed basis vector has `ℓ₁` norm at most one.
      calc
        ‖toLp (1 : ENNReal) (Pi.single i (Real.sign (y i)) : ι → ℝ)‖ =
            ‖Real.sign (y i)‖ := by
          simp
        _ ≤ 1 := by
          rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
          · simp [Real.sign_of_neg hneg]
          · simp [hzero]
          · simp [Real.sign_of_pos hpos]
    have hvalue :
        ‖T (toLp (1 : ENNReal) (Pi.single i (Real.sign (y i)) : ι → ℝ))‖ = |y i| := by
      -- Pairing against the signed basis vector isolates the maximizing coordinate.
      have hsignmul : |Real.sign (y i) * y i| = |y i| := by
        rcases lt_trichotomy (y i) 0 with hneg | hzero | hpos
        · simp [Real.sign_of_neg hneg, abs_of_neg hneg]
        · simp [hzero]
        · simp [Real.sign_of_pos hpos, abs_of_pos hpos]
      simpa [T, lpPairingDual_apply, single_dotProduct, Real.norm_eq_abs] using hsignmul
    have hcoord : ‖toLp (⊤ : ENNReal) y‖ = |y i| :=
      linf_norm_eq_abs_of_coordinate_maximizer y i hmax
    have hlower : ‖toLp (⊤ : ENNReal) y‖ ≤ ‖T‖ := by
      -- The maximizing coordinate witness attains the operator norm lower bound.
      calc
        ‖toLp (⊤ : ENNReal) y‖ =
            ‖T (toLp (1 : ENNReal) (Pi.single i (Real.sign (y i)) : ι → ℝ))‖ := by
          rw [hcoord, hvalue]
        _ ≤ ‖T‖ := by
          simpa [T] using
            T.unit_le_opNorm
              (toLp (1 : ENNReal) (Pi.single i (Real.sign (y i)) : ι → ℝ)) hunit
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact le_antisymm hupper hlower
  | inl hι =>
    have hy : y = 0 := Subsingleton.elim _ _
    -- In the empty-index case every vector and pairing functional is zero.
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    simp [hy]

/-- The endpoint `ℓ₁` coordinate pairing has operator norm equal to the `ℓ∞` norm of its coefficient vector. -/
theorem lpPairingDual_one_operatorNorm_eq_linf
    (a : WithLp (⊤ : ENNReal) (ι → ℝ)) :
    ‖LinearMap.toContinuousLinearMap (lpPairingDual (1 : ENNReal) (ofLp a))‖ = ‖ofLp a‖ := by
  rw [← dualNorm_eq_toContinuousLinearMap_norm]
  simpa [PiLp.norm_toLp] using dualNorm_lpPairingDual_one_eq_linf (ofLp a)

/-- The coordinate sign vector has `ℓ∞` norm at most `1`. -/
private theorem coordinateSignVector_norm_le_one (y : ι → ℝ) :
    ‖toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i))‖ ≤ 1 := by
  -- Each coordinate sign has norm at most one, so their supremum does too.
  have hnn : ‖toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i))‖₊ ≤ (1 : NNReal) := by
    rw [PiLp.nnnorm_toLp, Pi.nnnorm_def]
    refine Finset.sup_le fun i hi ↦ ?_
    exact_mod_cast abs_sign_le_one (y i)
  exact_mod_cast hnn

/-- In the `(∞, 1)` endpoint case, the coordinate pairing functional
has dual norm equal to the `ℓ₁` norm of its coefficient vector. -/
private theorem dualNorm_lpPairingDual_top_eq_l1 (y : ι → ℝ) :
    dualNorm (lpPairingDual (⊤ : ENNReal) y) = ‖toLp (1 : ENNReal) y‖ := by
  let T := LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) y)
  have hupper : ‖T‖ ≤ ‖toLp (1 : ENNReal) y‖ := by
    -- Bound each coordinate of `x` by its `ℓ∞` norm and sum the absolute coefficients of `y`.
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) ?_
    intro x
    calc
      ‖T x‖ = ‖dotProduct (ofLp x) y‖ := by
        simp [T, lpPairingDual_apply]
      _ ≤ ∑ i, ‖ofLp x i * y i‖ := by
        simpa [dotProduct] using norm_sum_le Finset.univ (fun i : ι ↦ ofLp x i * y i)
      _ = ∑ i, |ofLp x i| * |y i| := by
        simp [Real.norm_eq_abs]
      _ ≤ ∑ i, ‖x‖ * |y i| := by
        refine Finset.sum_le_sum ?_
        intro i hi
        gcongr
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i)
      _ = ‖x‖ * ∑ i, |y i| := by
        rw [Finset.mul_sum]
      _ = ‖x‖ * ‖toLp (1 : ENNReal) y‖ := by
        rw [PiLp.norm_eq_of_L1]
        simp [Real.norm_eq_abs]
      _ = ‖toLp (1 : ENNReal) y‖ * ‖x‖ := by
        ring
  have hunit : ‖toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i))‖ ≤ 1 :=
    coordinateSignVector_norm_le_one y
  have hvalue :
      ‖T (toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i)))‖ =
        ‖toLp (1 : ENNReal) y‖ := by
    -- Pairing against the sign vector adds the absolute values of the coefficients.
    have hsum_nonneg : 0 ≤ ∑ i, |y i| := by
      exact Finset.sum_nonneg fun i hi ↦ abs_nonneg _
    calc
      ‖T (toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i)))‖ =
          |dotProduct (fun i : ι ↦ Real.sign (y i)) y| := by
        simp [T, lpPairingDual_apply, Real.norm_eq_abs]
      _ = abs (∑ i, |y i|) := by
        congr 1
        rw [dotProduct]
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact real_sign_mul_eq_abs (y i)
      _ = ∑ i, |y i| := abs_of_nonneg hsum_nonneg
      _ = ‖toLp (1 : ENNReal) y‖ := by
        symm
        rw [PiLp.norm_eq_of_L1]
        simp [Real.norm_eq_abs]
  have hlower : ‖toLp (1 : ENNReal) y‖ ≤ ‖T‖ := by
    -- The sign vector witness attains the operator norm lower bound.
    calc
      ‖toLp (1 : ENNReal) y‖ =
          ‖T (toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i)))‖ := by
        rw [hvalue]
      _ ≤ ‖T‖ := by
        simpa [T] using
          T.unit_le_opNorm (toLp (⊤ : ENNReal) (fun i : ι ↦ Real.sign (y i))) hunit
  rw [dualNorm_eq_toContinuousLinearMap_norm]
  exact le_antisymm hupper hlower

/-- In the strict finite case `1 < p.toReal`, the coordinate pairing
functional has dual norm equal to the canonical conjugate-exponent norm. -/
private theorem dualNorm_lpPairingDual_eq_conjExponentLp_of_one_lt_toReal
    (hp : 1 < p.toReal) (y : ι → ℝ) :
    dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ := by
  let T := LinearMap.toContinuousLinearMap (lpPairingDual p y)
  have hpqReal : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal :=
    ENNReal.HolderConjugate.toReal hp
  have hupper : ‖T‖ ≤ ‖toLp (ENNReal.conjExponent p) y‖ := by
    -- Hölder bounds the pairing by the product of the `ℓ_p` and `ℓ_q` norms.
    let M : ℝ := ‖toLp (ENNReal.conjExponent p) y‖
    have hMnonneg : 0 ≤ M := by
      unfold M
      rw [PiLp.norm_eq_sum hpqReal.symm.pos]
      positivity
    refine ContinuousLinearMap.opNorm_le_bound T hMnonneg ?_
    intro x
    have hpPos : 0 < p.toReal := lt_trans zero_lt_one hp
    have hqPos : 0 < (ENNReal.conjExponent p).toReal := hpqReal.symm.pos
    calc
      ‖T x‖ = ‖∑ i, ofLp x i * y i‖ := by
        simp [T, lpPairingDual_apply, dotProduct]
      _ ≤ ∑ i, ‖ofLp x i * y i‖ := by
        simpa using norm_sum_le Finset.univ (fun i : ι ↦ ofLp x i * y i)
      _ = ∑ i, |ofLp x i| * |y i| := by
        simp [Real.norm_eq_abs]
      _ ≤ (∑ i, |ofLp x i| ^ p.toReal) ^ (1 / p.toReal) *
            (∑ i, |y i| ^ (ENNReal.conjExponent p).toReal) ^
              (1 / (ENNReal.conjExponent p).toReal) := by
        simpa using
          (Real.inner_le_Lp_mul_Lq (s := Finset.univ) (f := fun i : ι ↦ |ofLp x i|)
            (g := fun i : ι ↦ |y i|) hpqReal)
      _ = ‖x‖ * ‖toLp (ENNReal.conjExponent p) y‖ := by
        rw [PiLp.norm_eq_sum hpPos x,
          PiLp.norm_eq_sum hqPos (toLp (ENNReal.conjExponent p) y)]
        simp [Real.norm_eq_abs]
      _ = M * ‖x‖ := by
        simp [M, mul_comm]
  have hlower : ‖toLp (ENNReal.conjExponent p) y‖ ≤ ‖T‖ := by
    -- Transport the `NNReal.isGreatest_Lp` extremizer to a signed real witness in the `ℓ_p` ball.
    let f : ι → NNReal := fun i ↦ ⟨|y i|, abs_nonneg _⟩
    have hgreatest := NNReal.isGreatest_Lp (s := Finset.univ) f hpqReal.symm
    rcases hgreatest.1 with ⟨g, hgball, hgvalue⟩
    let x : ι → ℝ := fun i ↦ Real.sign (y i) * (g i : ℝ)
    have hpPos : 0 < p.toReal := lt_trans zero_lt_one hp
    have hxnorm : ‖toLp p x‖ ≤ 1 := by
      have hpow_le : ∑ i, |x i| ^ p.toReal ≤ ∑ i, (g i : ℝ) ^ p.toReal := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hxle : |x i| ≤ (g i : ℝ) := by
          calc
            |x i| = |Real.sign (y i)| * (g i : ℝ) := by
              simp [x, abs_mul]
            _ ≤ 1 * (g i : ℝ) := by
              gcongr
              exact abs_sign_le_one (y i)
            _ = (g i : ℝ) := by
              ring
        exact Real.rpow_le_rpow (abs_nonneg _) hxle hpPos.le
      have hgballReal : ∑ i, (g i : ℝ) ^ p.toReal ≤ 1 := by
        exact_mod_cast hgball
      have hxsum_nonneg : 0 ≤ ∑ i, |x i| ^ p.toReal := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        exact Real.rpow_nonneg (abs_nonneg _) _
      have hsum_nonneg : 0 ≤ ∑ i, (g i : ℝ) ^ p.toReal := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        exact Real.rpow_nonneg (show 0 ≤ (g i : ℝ) by exact_mod_cast (g i).property) _
      calc
        ‖toLp p x‖ = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
          rw [PiLp.norm_eq_sum hpPos (toLp p x)]
          simp [x]
        _ ≤ (∑ i, (g i : ℝ) ^ p.toReal) ^ (1 / p.toReal) := by
          exact Real.rpow_le_rpow hxsum_nonneg hpow_le (by positivity)
        _ ≤ 1 := by
          exact Real.rpow_le_one hsum_nonneg hgballReal (by positivity)
    have hgvalueReal : ∑ i, (f i : ℝ) * (g i : ℝ) = ‖toLp (ENNReal.conjExponent p) y‖ := by
      have hqPos : 0 < (ENNReal.conjExponent p).toReal := hpqReal.symm.pos
      rw [PiLp.norm_eq_sum hqPos]
      simp only [Real.norm_eq_abs]
      change ∑ i, (f i : ℝ) * (g i : ℝ) =
        (∑ i, (f i : ℝ) ^ (ENNReal.conjExponent p).toReal) ^
          (1 / (ENNReal.conjExponent p).toReal)
      exact_mod_cast hgvalue
    have hsum_eq : ∑ i, (g i : ℝ) * |y i| = ∑ i, (f i : ℝ) * (g i : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      calc
        (g i : ℝ) * |y i| = (g i : ℝ) * (f i : ℝ) := by
          rfl
        _ = (f i : ℝ) * (g i : ℝ) := by
          ring
    have hdot : dotProduct x y = ∑ i, (g i : ℝ) * |y i| := by
      rw [dotProduct]
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [x]
      calc
        Real.sign (y i) * (g i : ℝ) * y i = (g i : ℝ) * (Real.sign (y i) * y i) := by
          ring
        _ = (g i : ℝ) * |y i| := by
          rw [real_sign_mul_eq_abs]
    have hvalue : ‖T (toLp p x)‖ = ‖toLp (ENNReal.conjExponent p) y‖ := by
      have hsum_nonneg : 0 ≤ ∑ i, (g i : ℝ) * |y i| := by
        refine Finset.sum_nonneg fun i hi ↦ ?_
        exact mul_nonneg (show 0 ≤ (g i : ℝ) by exact_mod_cast (g i).property) (abs_nonneg _)
      calc
        ‖T (toLp p x)‖ = |dotProduct x y| := by
          simp [T, lpPairingDual_apply, Real.norm_eq_abs]
        _ = abs (∑ i, (g i : ℝ) * |y i|) := by
          rw [hdot]
        _ = ∑ i, (g i : ℝ) * |y i| := abs_of_nonneg hsum_nonneg
        _ = ‖toLp (ENNReal.conjExponent p) y‖ := by
          rw [hsum_eq, hgvalueReal]
    calc
      ‖toLp (ENNReal.conjExponent p) y‖ = ‖T (toLp p x)‖ := hvalue.symm
      _ ≤ ‖T‖ := by
        simpa [T] using T.unit_le_opNorm (toLp p x) hxnorm
  rw [dualNorm_eq_toContinuousLinearMap_norm]
  exact le_antisymm hupper hlower

/-- For `1 ≤ p`, the dual norm of the coordinate-pairing functional equals the
norm of the coefficient vector at the canonical conjugate exponent, including the endpoints. -/
theorem dualNorm_lpPairingDual_eq_conjExponent_lp_norm (y : ι → ℝ) :
    dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ := by
  -- Handle the endpoint exponents directly, and use the `NNReal` extremizer
  -- only in the strict finite branch where Hölder conjugacy lives in `ℝ`.
  by_cases hp1 : p = 1
  · subst p
    have hone : ENNReal.conjExponent (1 : ENNReal) = ⊤ := by
      simp [ENNReal.conjExponent]
    calc
      dualNorm (lpPairingDual (1 : ENNReal) y) = ‖toLp (⊤ : ENNReal) y‖ :=
        dualNorm_lpPairingDual_one_eq_linf y
      _ = ‖toLp (ENNReal.conjExponent (1 : ENNReal)) y‖ := by
        rw [hone]
  · by_cases hpTop : p = ⊤
    · subst p
      have htop : ENNReal.conjExponent (⊤ : ENNReal) = 1 := by
        simp [ENNReal.conjExponent]
      calc
        dualNorm (lpPairingDual (⊤ : ENNReal) y) = ‖toLp (1 : ENNReal) y‖ :=
          dualNorm_lpPairingDual_top_eq_l1 y
        _ = ‖toLp (ENNReal.conjExponent (⊤ : ENNReal)) y‖ := by
          rw [htop]
    · have hp1le : 1 ≤ p.toReal := by
        exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpTop).2 Fact.out
      have hpRealNe : p.toReal ≠ 1 := by
        intro hpRealEq
        apply hp1
        exact (ENNReal.toReal_eq_one_iff p).mp hpRealEq
      have hpReal : 1 < p.toReal := lt_of_le_of_ne hp1le hpRealNe.symm
      exact dualNorm_lpPairingDual_eq_conjExponentLp_of_one_lt_toReal hpReal y

/-- For `1 ≤ p`, the supremum of the coordinate pairing over the closed `ℓp` unit ball is
the norm of the coefficient vector at the canonical conjugate exponent. -/
theorem unit_lp_pairing_sSup_eq_conjExponent_lp_norm (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      ‖toLp (ENNReal.conjExponent p) y‖ := by
  rw [unit_lp_pairing_sSup_eq_dualNorm, dualNorm_lpPairingDual_eq_conjExponent_lp_norm]

end

/-- The dual norm of the coordinate-pairing functional
on `WithLp p (ι → ℝ)` is the `l_q` norm of the coefficient vector whenever `p` and `q` are
Hölder-conjugate. -/
abbrev dualNorm_lpPairingDual_eq_conjugate_lp_norm
    (hpq : ENNReal.HolderConjugate p q) (y : ι → ℝ) :=
  -- Local instance justification (proof-local temporary data): the explicit hpq supplies PiLp's required Fact (1 ≤ p) at this compatibility boundary; adding an instance binder would change the original public API.
  letI : Fact (1 ≤ p) := ENNReal.HolderConjugate.factOneLeLeft hpq
  show dualNorm (lpPairingDual p y) = ‖toLp q y‖ from by
    have hcanon : dualNorm (lpPairingDual p y) = ‖toLp (ENNReal.conjExponent p) y‖ :=
      dualNorm_lpPairingDual_eq_conjExponent_lp_norm y
    rw [← @ENNReal.HolderConjugate.conjExponent_eq p q hpq]
    exact hcanon

/-- The supremum of the coordinate pairing over the closed `l_p` unit ball is the conjugate
`l_q` norm. -/
theorem unit_lp_pairing_sSup_eq_conjugate_lp_norm
    (hpq : ENNReal.HolderConjugate p q) (y : ι → ℝ) :
    sSup ((fun x : ι → ℝ ↦ dotProduct x y) '' {x | ‖toLp p x‖ ≤ 1}) =
      ‖toLp q y‖ := by
  -- Local instance justification (proof-local temporary data): the explicit hpq supplies PiLp's required Fact (1 ≤ p) at this compatibility boundary; adding an instance binder would change the original public API.
  letI : Fact (1 ≤ p) := ENNReal.HolderConjugate.factOneLeLeft hpq
  rw [← (@ENNReal.HolderConjugate.conjExponent_eq p q hpq)]
  exact unit_lp_pairing_sSup_eq_conjExponent_lp_norm y

end


section

variable {n : ℕ} {p q : ENNReal}

/-- The support function of an `ℓp` unit ball is the conjugate `ℓq` norm under a Holder-conjugacy hypothesis. -/
theorem support_function_lp_unit_ball_eq_conjugate_lp_norm
    (hpq : ENNReal.HolderConjugate p q) (y : Fin n → ℝ) :
    support_function {x : Fin n → ℝ | ‖toLp p x‖ ≤ 1} (dotProductBilin ℝ ℝ y) =
      (‖toLp q y‖ : EReal) := by
  let hp : 1 ≤ p := by
    -- Local instance justification (proof-local temporary data): the explicit HolderConjugate proof supplies the canonical relation required by the existing exponent API.
    letI : ENNReal.HolderConjugate p q := hpq
    simpa using ENNReal.HolderConjugate.one_le p q
  -- Local instance justification (proof-local temporary data): the explicit HolderConjugate hypothesis yields the Fact required by the existing lp norm API.
  letI : Fact (1 ≤ p) := ⟨hp⟩
  rw [SupportFunction.support_function_apply]
  let S : Set (Fin n → ℝ) := {x : Fin n → ℝ | ‖toLp p x‖ ≤ 1}
  rw [show ({x : Fin n → ℝ | ‖toLp p x‖ ≤ 1} : Set (Fin n → ℝ)) = S by rfl]
  have hbilin :
      (fun x : Fin n → ℝ ↦ (((dotProductBilin ℝ ℝ y) x : ℝ) : EReal)) =
        (fun x : Fin n → ℝ ↦ ((dotProduct x y : ℝ) : EReal)) := by
    funext x
    simp [dotProduct_comm]
  rw [hbilin]
  let T : Set ℝ := (fun x : Fin n → ℝ ↦ dotProduct x y) '' S
  have hq : ENNReal.conjExponent p = q := by
    -- Local instance justification (proof-local temporary data): the explicit HolderConjugate proof supplies the canonical relation required by the existing exponent API.
    letI : ENNReal.HolderConjugate p q := hpq
    exact ENNReal.HolderConjugate.conjExponent_eq
  have hS_nonempty : S.Nonempty := by
    refine ⟨0, ?_⟩
    simp [S]
  have hS_eq :
      S = WithLp.ofLp '' closedBall (0 : WithLp p (Fin n → ℝ)) 1 := by
    ext x
    constructor
    · intro hx
      refine ⟨toLp p x, ?_, rfl⟩
      exact mem_closedBall_zero_iff.mpr hx
    · rintro ⟨x, hx, rfl⟩
      simpa [S] using (mem_closedBall_zero_iff.mp hx)
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_closedBall (0 : WithLp p (Fin n → ℝ)) 1).image
      (PiLp.continuous_ofLp (p := p) (β := fun _ : Fin n ↦ ℝ))
  have hT_bdd : BddAbove T := by
    exact hS_compact.bddAbove_image
      (by
        simpa [dotProduct_comm] using!
          (((dotProductBilin ℝ ℝ y).toContinuousLinearMap.continuous).continuousOn :
            ContinuousOn (fun x : Fin n → ℝ ↦ ((dotProductBilin ℝ ℝ y) x : ℝ)) S))
  let f : S → ℝ := fun x ↦ dotProduct x.1 y
  have hT_range : Set.range f = T := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rcases hS_nonempty with ⟨x0, hx0⟩
  -- Local instance justification (proof-local temporary data): compact supremum transport requires the nonempty subtype witness constructed above.
  letI : Nonempty S := ⟨⟨x0, hx0⟩⟩
  have hsup_coe_top :
      (⨆ x : S, ((f x : ℝ) : WithTop ℝ)) = ((⨆ x : S, f x : ℝ) : WithTop ℝ) := by
    symm
    exact WithTop.coe_iSup (f := f) (by simpa [hT_range] using hT_bdd)
  have hsup_coe :
      (⨆ x : S, ((f x : ℝ) : EReal)) = ((⨆ x : S, f x : ℝ) : EReal) := by
    change (⨆ x : S, ((f x : ℝ) : WithBot (WithTop ℝ))) =
      ((⨆ x : S, f x : ℝ) : WithBot (WithTop ℝ))
    simpa using
      ((WithBot.coe_iSup (f := fun x : S ↦ ((f x : ℝ) : WithTop ℝ))
          (OrderTop.bddAbove _)).symm.trans
        (congrArg (fun t : WithTop ℝ ↦ (t : WithBot (WithTop ℝ))) hsup_coe_top))
  calc
    sSup ((fun x : Fin n → ℝ ↦ ((dotProduct x y : ℝ) : EReal)) '' S) =
        (⨆ x : S, ((f x : ℝ) : EReal)) := by
          rw [sSup_image']
    _ = ((⨆ x : S, f x : ℝ) : EReal) := hsup_coe
    _ = ((sSup T : ℝ) : EReal) := by
          congr 1
          symm
          simpa [T, f] using
            (sSup_image' (s := S) (f := fun x : Fin n → ℝ ↦ dotProduct x y))
    _ = (‖toLp (ENNReal.conjExponent p) y‖ : EReal) := by
          exact_mod_cast unit_lp_pairing_sSup_eq_conjExponent_lp_norm (p := p) y
    _ = (‖toLp q y‖ : EReal) := by rw [hq]


end


section
variable {ι : Type*} [Fintype ι]
-- Local declaration justification (source-local notation): this endpoint theorem uses the finite-coordinate `WithLp 1` abbreviation in its binders.
local notation "E" => WithLp 1 (ι → ℝ)


/-- the `(∞, 1)` pairing functional has operator norm equal to the
`ℓ₁` norm of its coefficient vector. -/
lemma lpPairingDual_top_norm_eq_l1 (x : E) :
    ‖LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp x))‖ = ‖x‖ := by
  -- Specialize the canonical conjugate-exponent dual-norm formula to `p = ∞`.
  -- Local instance justification (proof-local temporary data): the endpoint conjugate-exponent calculation needs the canonical `1 ≤ ⊤` fact only inside this proof.
  letI : Fact (1 ≤ (⊤ : ENNReal)) := ⟨by simp⟩
  have htop : ENNReal.conjExponent (⊤ : ENNReal) = 1 := by
    simp [ENNReal.conjExponent]
  have hconj : ‖toLp (ENNReal.conjExponent (⊤ : ENNReal)) (ofLp x)‖ = ‖x‖ := by
    rw [htop]
  rw [← dualNorm_eq_toContinuousLinearMap_norm]
  exact (dualNorm_lpPairingDual_eq_conjExponent_lp_norm
      (p := (⊤ : ENNReal)) (y := ofLp x)).trans hconj


/-- if a coefficient vector pairs with every `ℓ∞` vector by at most
its `ℓ∞` norm, then its `ℓ₁` norm is at most `1`. -/
lemma l1Norm_le_one_of_dot_le_linf (x : WithLp 1 (ι → ℝ))
    (hx : ∀ v : ι → ℝ, dotProduct v (ofLp x) ≤ ‖v‖) :
    ‖x‖ ≤ 1 := by
  -- Upgrade the support bound to an operator-norm bound on the `ℓ∞` pairing functional.
  have habs : ∀ v : ι → ℝ, |dotProduct v (ofLp x)| ≤ ‖v‖ := by
    intro v
    have hv := hx v
    have hneg := hx (-v)
    have hlower : -‖v‖ ≤ dotProduct v (ofLp x) := by
      have : -(dotProduct v (ofLp x)) ≤ ‖v‖ := by
        simpa [neg_dotProduct] using hneg
      linarith
    exact abs_le.2 ⟨hlower, hv⟩
  have hop : ‖LinearMap.toContinuousLinearMap (lpPairingDual (⊤ : ENNReal) (ofLp x))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro z
    simpa [lpPairingDual_apply] using habs (ofLp z)
  -- Read the operator-norm bound back as an `ℓ₁` bound.
  rw [lpPairingDual_top_norm_eq_l1] at hop
  exact hop


end

namespace CoordinatePairing

variable {ι : Type*}

/-- The cube vertex with coordinate `1` where `y` is nonnegative and `-1` elsewhere. -/
def signVertex (y : ι → ℝ) : ι → ℝ :=
  fun i => if 0 ≤ y i then 1 else -1

/-- The coordinate of the sign vertex takes the value `1` at zero. -/
theorem signVertex_apply (y : ι → ℝ) (i : ι) :
    signVertex y i = if 0 ≤ y i then 1 else -1 :=
  rfl

variable [Fintype ι]

/-- The sign vertex lies in the closed sup-norm unit ball. -/
theorem norm_signVertex_le_one (y : ι → ℝ) : ‖signVertex y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 ?_
  intro i
  by_cases h : 0 ≤ y i <;> simp [signVertex_apply, h]

/-- Pairing with the sign vertex attains the sum of absolute coordinate values
on the sup-norm unit ball. -/
lemma sum_signVertex_mul (y : ι → ℝ) :
    (∑ i, signVertex y i * y i) = ∑ i, |y i| := by
  classical
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : 0 ≤ y i
  · simp [signVertex, h, abs_of_nonneg h]
  · have hneg : y i < 0 := lt_of_not_ge h
    simp [signVertex, h, abs_of_neg hneg]

/-- The dot product is bounded by the sup norm of `u` times the sum of absolute
coordinate values of `y`. -/
lemma dot_le_norm_mul_sum_abs (u y : ι → ℝ) :
    (∑ i, u i * y i) ≤ ‖u‖ * (∑ i, |y i|) := by
  classical
  -- bound each term and then sum
  have hterm : ∀ i : ι, u i * y i ≤ ‖u‖ * |y i| := by
    intro i
    have hy : 0 ≤ |y i| := abs_nonneg _
    have hu : |u i| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
    calc
      u i * y i ≤ |u i * y i| := le_abs_self _
      _ = |u i| * |y i| := by simp [abs_mul]
      _ ≤ ‖u‖ * |y i| := by
        -- first replace `|u i|` by `‖u‖`
        have : |u i| * |y i| ≤ ‖u‖ * |y i| := mul_le_mul_of_nonneg_right hu hy
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
  calc
    (∑ i, u i * y i) ≤ ∑ i, ‖u‖ * |y i| := by
      refine Finset.sum_le_sum ?_
      intro i hi
      exact hterm i
    _ = ‖u‖ * (∑ i, |y i|) := by simp [Finset.mul_sum]

end CoordinatePairing
