/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rational and dyadic approximation in the nonnegative reals

The nonnegative rationals have dense image in the nonnegative reals.
The right dyadic approximation of a nonnegative real rounds it up to
the next point of a mesh of spacing `2⁻ⁿ`, leaving mesh points fixed.
These approximations lie above or at the original value and converge to it
as the mesh spacing tends to zero.
-/

namespace NNReal

/-- Nonnegative rational numbers have dense image in the nonnegative real numbers. -/
public theorem denseRange_nnratCast : DenseRange (fun q : ℚ≥0 ↦ (q : NNReal)) := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < (b : ℝ) from hab)
  have hq : 0 ≤ q := Rat.cast_nonneg.mp (le_trans a.property (le_of_lt haq))
  refine ⟨NNRat.cast (⟨q, hq⟩ : ℚ≥0), ⟨(⟨q, hq⟩ : ℚ≥0), rfl⟩, ?_, ?_⟩
  · exact_mod_cast haq
  · exact_mod_cast hqb

open Filter
open scoped Topology

/-- The right-dyadic approximation of `t` at level `n` rounds `t * 2^n` up to a natural
number and divides the result by `2^n`. -/
@[expose] public noncomputable def dyadicRightApprox (t : NNReal) (n : ℕ) : NNReal :=
  ((Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) : ℕ) : NNReal) / (2 : NNReal) ^ n

/-- The right-dyadic approximation is at least the original nonnegative real. -/
public lemma le_dyadicRightApprox (t : NNReal) (n : ℕ) :
    t ≤ dyadicRightApprox t n := by
  -- Proof comment: `Nat.ceil` rounds the scaled time upward, so dividing back by `2^n` stays on
  -- or to the right of `t`.
  unfold dyadicRightApprox
  have hpow_pos : 0 < (2 : NNReal) ^ n := by positivity
  have hceil :
      (t : ℝ) * (2 : ℝ) ^ n ≤ (Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) : ℝ) := by
    exact Nat.le_ceil _
  rw [le_div_iff₀ hpow_pos]
  exact_mod_cast hceil

/-- The right-dyadic approximations of a nonnegative real converge to it as the mesh tends
to zero. -/
public lemma tendsto_dyadicRightApprox (t : NNReal) :
    Tendsto (dyadicRightApprox t) atTop (𝓝 t) := by
  -- Proof comment: this is the standard limit `ceil (t x) / x → t` along the powers `x = 2^n`.
  refine (NNReal.tendsto_coe).mp ?_
  simpa [dyadicRightApprox, Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (a := (t : ℝ)) t.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))

end NNReal
