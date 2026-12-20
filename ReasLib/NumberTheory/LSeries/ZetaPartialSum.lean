/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import ReasLib.Analysis.SpecialFunctions.Pow.OfReal
public import ReasLib.Analysis.EulerMaclaurin
public import ReasLib.Analysis.SpecialFunctions.Pow.NatCast
public import ReasLib.NumberTheory.LSeries.ZetaAbelKernel

/-!
# Abel summation at arbitrary real cutoffs

Subtracting the boundary terms and fractional-part tail makes the
partial sum independent of its cutoff throughout the right half-plane
away from the pole. In the domain of absolute convergence its value is ζ.
-/

@[expose] public section

open scoped Topology
open Set Filter MeasureTheory Complex ZetaAbelFractKernel

namespace riemannZeta

variable {s : ℂ} {a b : ℝ}

noncomputable def abelBoundary (x : ℝ) (s : ℂ) : ℂ :=
  (x : ℂ) ^ (1 - s) / (1 - s) - ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s)

noncomputable def abelTerm (x : ℝ) (s : ℂ) : ℂ :=
  abelBoundary x s + s * ∫ t in Ioi x, zetaAbelFractKernel s t

/-- The finite sum between positive real endpoints is a difference of
Abel boundary terms. -/
theorem sum_Ioc_cpow_neg_finite (ha : 0 < a) (hab : a ≤ b) (hs₁ : s ≠ 1) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℂ) ^ (-s)) =
      abelBoundary b s - abelBoundary a s - s * ∫ x in a..b, zetaAbelFractKernel s x := by
  let f (x : ℝ) := (x : ℂ) ^ (-s)
  have hd (x : ℝ) (hx : x ∈ Icc a b) : DifferentiableAt ℝ f x := by
    exact (hasDerivAt_ofReal_cpow (ha.trans_le hx.1).ne' (-s)).differentiableAt
  have hi : IntegrableOn (deriv f) (Icc a b) volume :=
    (continuousOn_deriv_ofReal_cpow (-s) (s := Icc a b)
      (by simp [ha.not_ge])).integrableOn_compact isCompact_Icc
  have h := Finset.sum_Ioc_eq_integral_add_fract (0 : ℂ) ha.le hab hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  have hd' : (∫ t in a..b, ((Int.fract t : ℝ) : ℂ) * deriv f t) =
      -s * ∫ t in a..b, zetaAbelFractKernel s t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    unfold f zetaAbelFractKernel
    rw [(hasDerivAt_ofReal_cpow (ha.trans_le ht.1).ne' (-s)).deriv]
    ring
  simp only [sub_zero, show RCLike.ofReal (K := ℂ) = Complex.ofReal from rfl] at h
  rw [hd'] at h
  simp only [f, ofReal_natCast] at h
  have hc := integral_cpow (a := a) (b := b) (r := -s) (Or.inr
    ⟨fun h ↦ hs₁ (neg_inj.mp h), by simp [uIcc_of_le hab, ha.not_ge]⟩)
  rw [show -s + 1 = 1 - s by ring] at hc
  rw [h, hc]
  unfold abelBoundary
  ring

/-- For positive real part the finite integral splits into two convergent tails. -/
theorem sum_Ioc_cpow_neg (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k : ℂ) ^ (-s)) = abelTerm b s - abelTerm a s := by
  have hsplit : (∫ u in Ioi a, zetaAbelFractKernel s u) =
      (∫ u in a..b, zetaAbelFractKernel s u) + ∫ u in Ioi b, zetaAbelFractKernel s u :=
    mellinTail.split ha hab locallyIntegrable_fract isBigO_fract hs
  rw [sum_Ioc_cpow_neg_finite ha hab hs₁, abelTerm, abelTerm, hsplit]
  ring

/-- The corrected sum is independent of the endpoint, even below one. -/
theorem sum_sub_abelTerm_eq (ha : 0 < a) (hb : 0 < b) (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, (n : ℂ) ^ (-s)) - abelTerm a s =
      (∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℂ) ^ (-s)) - abelTerm b s := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  have h := Finset.sum_Ioc_consecutive (fun n : ℕ ↦ (n : ℂ) ^ (-s)) (Nat.zero_le _)
    (Nat.floor_mono hab)
  rw [sum_Ioc_cpow_neg ha hab hs hs₁, ← Finset.Icc_succ_left_eq_Ioc,
    ← Finset.Icc_succ_left_eq_Ioc, show Order.succ (0 : ℕ) = 1 from rfl] at h
  rw [← h]
  ring

theorem tendsto_abelTerm_zero (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ abelTerm N s) atTop (𝓝 0) := by
  have ht := (mellinTail.tendsto_zero locallyIntegrable_fract isBigO_fract
    (zero_lt_one.trans hs)).comp tendsto_natCast_atTop_atTop
  simpa [abelTerm, abelBoundary, Function.comp_def, mellinTail, zetaAbelFractKernel] using
    ((tendsto_natCast_cpow_one_sub hs).div_const (1 - s)).add (ht.const_mul s)

theorem tendsto_sum_cpow_neg (hs : 1 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) atTop (𝓝 (riemannZeta s)) := by
  have hl := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s) 1).mpr
    (Complex.summable_one_div_nat_cpow.mpr hs)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa only [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_add, Nat.cast_one, cpow_neg, one_div]
    using hl.tendsto_sum_tsum_nat

end riemannZeta
