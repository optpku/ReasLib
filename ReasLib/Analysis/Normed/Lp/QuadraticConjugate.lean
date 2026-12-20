/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Sign
import ReasLib.Algebra.Order.Ring.Abs
import ReasLib.Algebra.Order.Ring.Quadratic
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic conjugacy for finite ℓ¹ and ℓ∞ norms

For a positive scale `L`, the supremum of a shifted coordinate pairing
penalized by the squared ℓ∞ norm times `1 / (2 * L)` is the original pairing
plus the squared ℓ¹ norm times `L / 2`. A maximizing shift saturates the
coordinate bound `L * ‖h‖₁` with the sign of `h` at each nonzero coordinate
of the paired vector `h`.
-/

public section

open scoped BigOperators

namespace ReasLib

/-- On a finite coordinate type, the linear pairing with `g` plus the squared ℓ¹ norm
of `h` scaled by `L / 2` is the supremum of the pairing with `g + s` minus the squared
supremum norm of `s` scaled by `1 / (2 * L)`, for `L > 0`. -/
lemma l1Quadratic_eq_sSup_linf {ι : Type*} [Fintype ι] (g h : ι → ℝ) (L : ℝ) (hL : 0 < L) :
    (∑ i, g i * h i) + (1 / 2 : ℝ) * L * (∑ i, |h i|) ^ (2 : ℕ) =
      sSup
        ((fun s : ι → ℝ =>
            (∑ i, (g i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
          (Set.univ : Set (ι → ℝ))) := by
  classical
  let a : ℝ := ∑ i, |h i|
  let Φ : (ι → ℝ) → ℝ := fun s =>
    (∑ i, (g i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)
  let S : Set ℝ := Φ '' (Set.univ : Set (ι → ℝ))
  have hsum :
      ∀ s : ι → ℝ, (∑ i, (g i + s i) * h i) = (∑ i, g i * h i) + ∑ i, s i * h i := by
    intro s
    calc
      ∑ i, (g i + s i) * h i
          = ∑ i, (g i * h i + s i * h i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [add_mul]
      _ = (∑ i, g i * h i) + ∑ i, s i * h i := by
            simpa using
              (Finset.sum_add_distrib (s := Finset.univ)
                (f := fun i => g i * h i) (g := fun i => s i * h i))
  have hpoint : ∀ s, Φ s ≤ (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    intro s
    have hsum_le : ∑ i, s i * h i ≤ ‖s‖ * a :=
      CoordinatePairing.dot_le_norm_mul_sum_abs s h
    have hquad :
        ‖s‖ * a - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) :=
      Real.mul_sub_scaled_sq_le (r := ‖s‖) (a := a) (L := L) hL
    have htmp :
        ∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
      linarith
    calc
      Φ s = (∑ i, g i * h i) +
          (∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) := by
            simp [Φ, hsum, sub_eq_add_neg, add_assoc]
      _ ≤ (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
            linarith
  have hBdd : BddAbove S := by
    refine ⟨(∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ), ?_⟩
    rintro r ⟨s, -, rfl⟩
    exact hpoint s
  have hS_nonempty : S.Nonempty := by
    refine ⟨Φ 0, ?_⟩
    exact ⟨0, by simp [Φ]⟩
  have hsup_le : sSup S ≤ (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    refine csSup_le hS_nonempty ?_
    intro r hr
    rcases hr with ⟨s, -, rfl⟩
    exact hpoint s
  let sstar : ι → ℝ := fun i => L * a * Real.sign (h i)
  have hsum_star : ∑ i, sstar i * h i = L * a * a := by
    have hsum_sign : ∑ i, Real.sign (h i) * h i = a := by
      have hsum' : ∑ i, Real.sign (h i) * h i = ∑ i, |h i| := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa only [sub_zero, zero_sub, abs_neg, mul_comm] using
          Real.sub_mul_sign_eq_abs_sub (h i) 0
      simpa [a] using hsum'
    calc
      ∑ i, sstar i * h i
          = ∑ i, (L * a) * (Real.sign (h i) * h i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [sstar, mul_assoc, mul_left_comm, mul_comm]
      _ = (L * a) * ∑ i, Real.sign (h i) * h i := by
            symm
            simpa using
              (Finset.mul_sum (a := L * a) (s := Finset.univ)
                (f := fun i => Real.sign (h i) * h i))
      _ = L * a * a := by simp [hsum_sign, mul_assoc]
  have hnorm_star : ‖sstar‖ = L * a := by
    have ha_nonneg : 0 ≤ a := by
      exact Finset.sum_nonneg (fun i hi => abs_nonneg _)
    have hLa_nonneg : 0 ≤ L * a := mul_nonneg (le_of_lt hL) ha_nonneg
    have hnorm_le : ‖sstar‖ ≤ L * a := by
      refine (pi_norm_le_iff_of_nonneg hLa_nonneg).2 ?_
      intro i
      have hsign_le : |Real.sign (h i)| ≤ (1 : ℝ) := by
        rcases Real.sign_apply_eq (h i) with hneg | hzero | hpos
        · simp [hneg]
        · simp [hzero]
        · simp [hpos]
      have habs : ‖sstar i‖ = |L * a| * |Real.sign (h i)| := by
        simp [sstar, Real.norm_eq_abs, abs_mul, mul_left_comm, mul_comm]
      have hle : |L * a| * |Real.sign (h i)| ≤ |L * a| * (1 : ℝ) :=
        mul_le_mul_of_nonneg_left hsign_le (abs_nonneg _)
      have hle' : |L * a| * (1 : ℝ) = L * a := by
        simp [abs_of_nonneg hLa_nonneg]
      calc
        ‖sstar i‖ = |L * a| * |Real.sign (h i)| := habs
        _ ≤ |L * a| * (1 : ℝ) := hle
        _ = L * a := hle'
    by_cases ha : a = 0
    · have ha' : a = 0 := ha
      have : sstar = 0 := by
        funext i
        simp [sstar, ha']
      simp [this, ha']
    · have hex : ∃ i, h i ≠ 0 := by
        by_contra hzero
        have hzero' : ∀ i, h i = 0 := by
          intro i
          by_contra hi
          exact hzero ⟨i, hi⟩
        have hsum_zero : a = 0 := by
          simp [a, hzero']
        exact ha hsum_zero
      rcases hex with ⟨i0, hi0⟩
      have hsign_abs : |Real.sign (h i0)| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (h i0) hi0 with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      have hnorm_ge : L * a ≤ ‖sstar‖ := by
        have hcoord : |sstar i0| = L * a := by
          have hLa : |L * a| = L * a := abs_of_nonneg hLa_nonneg
          calc
            |sstar i0| = |L * a| * |Real.sign (h i0)| := by
              simp [sstar, abs_mul, mul_left_comm, mul_comm]
            _ = |L * a| := by simp [hsign_abs]
            _ = L * a := hLa
        have hle : |sstar i0| ≤ ‖sstar‖ := by
          simpa using (norm_le_pi_norm (f := sstar) i0)
        simpa [hcoord] using hle
      exact le_antisymm hnorm_le hnorm_ge
  have hval :
      Φ sstar = (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    have hL' : L ≠ 0 := by linarith
    calc
      Φ sstar
          = (∑ i, g i * h i) + (∑ i, sstar i * h i) -
              (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) := by
                simp [Φ, hsum, sub_eq_add_neg, add_assoc]
      _ = (∑ i, g i * h i) + (L * a * a) -
              (1 / (2 * L)) * (L * a) ^ (2 : ℕ) := by
                simp [hsum_star, hnorm_star]
      _ = (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
            field_simp [hL']
            ring
  have hle_sup : (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) ≤ sSup S := by
    have hmem : Φ sstar ∈ S := by
      exact ⟨sstar, by simp [Φ]⟩
    have hsup_ge : Φ sstar ≤ sSup S := le_csSup hBdd hmem
    simpa [hval] using hsup_ge
  have hmain := le_antisymm hle_sup hsup_le
  simpa [S, Φ, a] using hmain

/-- For `L > 0`, a dual vector maximizes the finite ℓ¹/ℓ∞ quadratic payoff if each
coordinate is bounded in absolute value by `L * ∑ i, |h i|` and the vector attains
that bound with the sign of `h i` on every nonzero coordinate of `h`. -/
lemma l1Quadratic_linf_payoff_le_of_sign_match {ι : Type*} [Fintype ι] (g h sstar : ι → ℝ)
    (L : ℝ) (hL : 0 < L)
    (hmatch : ∀ i, h i ≠ 0 → sstar i = L * (∑ i, |h i|) * Real.sign (h i))
    (hbound : ∀ i, |sstar i| ≤ L * (∑ i, |h i|)) :
    ∀ s : ι → ℝ,
      (∑ i, (g i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤
        (∑ i, (g i + sstar i) * h i) - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) := by
  classical
  let a : ℝ := ∑ i, |h i|
  let Φ : (ι → ℝ) → ℝ := fun s =>
    (∑ i, (g i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)
  have hsum :
      ∀ s : ι → ℝ,
        ∑ i, (g i + s i) * h i = (∑ i, g i * h i) + ∑ i, s i * h i := by
    intro s
    calc
      ∑ i, (g i + s i) * h i = ∑ i, (g i * h i + s i * h i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [add_mul]
      _ = (∑ i, g i * h i) + ∑ i, s i * h i := by
        simpa using
          (Finset.sum_add_distrib (s := Finset.univ)
            (f := fun i => g i * h i) (g := fun i => s i * h i))
  have hsum_star : ∑ i, sstar i * h i = L * a * a := by
    have hsum' :
        ∑ i, sstar i * h i = ∑ i, L * a * (Real.sign (h i) * h i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hi0 : h i = 0
      · simp [hi0]
      · have hdef := hmatch i hi0
        have hdef' : sstar i = L * a * Real.sign (h i) := by
          simpa [a, mul_assoc, mul_left_comm, mul_comm] using hdef
        calc
          sstar i * h i = (L * a * Real.sign (h i)) * h i := by simp [hdef']
          _ = L * a * (Real.sign (h i) * h i) := by ring
    have hsum_sign : ∑ i, Real.sign (h i) * h i = a := by
      have hsum'' : ∑ i, Real.sign (h i) * h i = ∑ i, |h i| := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa [abs_neg, mul_comm] using Real.sub_mul_sign_eq_abs_sub (h i) 0
      simpa [a] using hsum''
    calc
      ∑ i, sstar i * h i = ∑ i, L * a * (Real.sign (h i) * h i) := hsum'
      _ = (L * a) * ∑ i, Real.sign (h i) * h i := by
            symm
            simpa using
              (Finset.mul_sum (a := L * a) (s := Finset.univ)
                (f := fun i => Real.sign (h i) * h i))
      _ = L * a * a := by
            simp [hsum_sign, mul_assoc]
  have hnorm_star : ‖sstar‖ = L * a := by
    have ha_nonneg : 0 ≤ a := Finset.sum_nonneg (fun i hi => abs_nonneg _)
    have hLa_nonneg : 0 ≤ L * a := mul_nonneg (le_of_lt hL) ha_nonneg
    have hnorm_le : ‖sstar‖ ≤ L * a := by
      refine (pi_norm_le_iff_of_nonneg hLa_nonneg).2 ?_
      intro i
      simpa [Real.norm_eq_abs, a] using (hbound i)
    by_cases ha : a = 0
    · have hzero : sstar = 0 := by
        funext i
        have hle : |sstar i| ≤ 0 := by simpa [a, ha] using (hbound i)
        have h0 : |sstar i| = 0 := le_antisymm hle (abs_nonneg _)
        simpa using (abs_eq_zero.mp h0)
      simp [hzero, ha]
    · have hex : ∃ i, h i ≠ 0 := by
        by_contra hzero
        have hzero' : ∀ i, h i = 0 := by
          intro i
          by_contra hi
          exact hzero ⟨i, hi⟩
        have hsum0 : a = 0 := by simp [a, hzero']
        exact ha hsum0
      rcases hex with ⟨i0, hi0⟩
      have hsign_abs : |Real.sign (h i0)| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (h i0) hi0 with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      have hcoord : |sstar i0| = L * a := by
        have hdef := hmatch i0 hi0
        have hdef' : sstar i0 = L * a * Real.sign (h i0) := by
          simpa [a, mul_assoc, mul_left_comm, mul_comm] using hdef
        have hLa : |L * a| = L * a := abs_of_nonneg hLa_nonneg
        calc
          |sstar i0| = |L * a| * |Real.sign (h i0)| := by
            simp [hdef', abs_mul, mul_left_comm, mul_comm]
          _ = |L * a| := by simp [hsign_abs]
          _ = L * a := hLa
      have hle : L * a ≤ ‖sstar‖ := by
        have hle' : |sstar i0| ≤ ‖sstar‖ := by
          simpa using (norm_le_pi_norm (f := sstar) i0)
        simpa [hcoord] using hle'
      exact le_antisymm hnorm_le hle
  have hval :
      Φ sstar = (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    have hL' : L ≠ 0 := by linarith
    calc
      Φ sstar =
          (∑ i, g i * h i) + (∑ i, sstar i * h i) -
            (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) := by
            simp [Φ, hsum, sub_eq_add_neg, add_assoc]
      _ = (∑ i, g i * h i) + (L * a * a) -
            (1 / (2 * L)) * (L * a) ^ (2 : ℕ) := by
            simp [hsum_star, hnorm_star]
      _ = (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
            field_simp [hL']
            ring
  intro s
  have hsum_le : ∑ i, s i * h i ≤ ‖s‖ * a :=
    CoordinatePairing.dot_le_norm_mul_sum_abs s h
  have hquad :
      ‖s‖ * a - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) :=
    Real.mul_sub_scaled_sq_le (r := ‖s‖) (a := a) (L := L) hL
  have hpoint : Φ s ≤ (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    have htmp :
        ∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
      linarith [hsum_le, hquad]
    calc
      Φ s = (∑ i, g i * h i) + (∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) := by
            simp [Φ, hsum s, sub_eq_add_neg, add_assoc]
      _ ≤ (∑ i, g i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
            linarith
  have hle' : Φ s ≤ Φ sstar := by
    simpa [hval] using hpoint
  simpa [Φ] using hle'

end ReasLib
