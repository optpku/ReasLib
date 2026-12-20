/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Selection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Power bounds near zero for semialgebraic functions

A nonnegative function `w` with semialgebraic graph on a right-hand interval
and right limit zero at zero satisfies `w t ≤ A * t ^ ε` on a smaller interval,
for some `A > 0` and `0 < ε ≤ 1`. A polynomial equation for the graph gives
the bound after factoring out the lowest powers of the input and of the value.
The remaining coefficients give a local estimate of an integer power of
`w t` by a constant times `t`.
-/

public section

open Filter Set
open scoped Topology

namespace Set

/-- Remove the maximal initial power of `Polynomial.X`
from a nonzero polynomial, leaving a nonzero constant coefficient. -/
private lemma factor_trailing_power {R : Type*} [Semiring R] {P : Polynomial R} (hP : P ≠ 0) :
    ∃ (j : ℕ) (Q : Polynomial R), P = Polynomial.X ^ j * Q ∧ Q.coeff 0 ≠ 0 := by
  -- The trailing degree gives both divisibility and the first nonzero coefficient.
  obtain ⟨Q, hQ⟩ := Polynomial.X_pow_dvd_iff.mpr
    (fun i hi ↦ Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi :
      ∀ i < P.natTrailingDegree, P.coeff i = 0)
  refine ⟨P.natTrailingDegree, Q, hQ, ?_⟩
  have heq := Polynomial.coeff_X_pow_mul Q P.natTrailingDegree 0
  rw [zero_add, ← hQ] at heq
  exact heq ▸ (mt Polynomial.trailingCoeff_eq_zero.mp hP)

/-- A nonnegative function with a semialgebraic graph and right limit zero at zero
is bounded above by a positive multiple of a power on a smaller right interval. -/
theorem exists_power_upper_bound_of_semialgebraic_graph {w : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hGraph : (scalarGraphOn w (Ioo 0 η)).isSemialgebraic)
    (hNonneg : ∀ t ∈ Ioo 0 η, 0 ≤ w t) (hLim : Tendsto w (𝓝[>] 0) (𝓝 0)) :
    ∃ (A ε δ : ℝ), 0 < A ∧ ε ∈ Ioc 0 1 ∧ δ ∈ Ioc 0 η ∧
      ∀ t ∈ Ioo 0 δ, w t ≤ A * t ^ ε := by
  classical
  obtain ⟨p, d, hd, hp⟩ := existsPolynomialEquationOnRightWindow hη hGraph
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr hd.1
  have hp₀ : p ≠ 0 := by
    rintro rfl
    have hz : specializeScalar (fun _ : Unit ↦ t₀) 0 = 0 := by simp [specializeScalar]
    exact (hp t₀ ht₀).1 hz
  -- Exchange the coordinates so the outer polynomial variable is the input `t`.
  let swap := Equiv.sumComm Unit Unit
  let P := MvPolynomial.optionEquivLeft ℝ Unit
    (MvPolynomial.rename (scalarOptionEquiv ∘ swap) p)
  have hRename : bivariateOfColumn P = MvPolynomial.rename swap p := by
    dsimp only [bivariateOfColumn, P]
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.rename_rename, ← Function.comp_assoc,
      Equiv.symm_comp_self, Function.id_comp]
  have hP : P ≠ 0 := by
    intro heq
    apply hp₀
    exact ((MvPolynomial.renameEquiv ℝ (swap.trans scalarOptionEquiv)).injective
      ((MvPolynomial.optionEquivLeft ℝ Unit).injective (heq.trans (map_zero _).symm)))
  let evalAt (t y : ℝ) := Polynomial.eval₂RingHom (MvPolynomial.eval (fun _ : Unit ↦ y)) t
  have hRoot (t : ℝ) (ht : t ∈ Ioo 0 d) : evalAt t (w t) P = 0 := by
    have hSwap : Sum.elim (fun _ : Unit ↦ w t) (fun _ : Unit ↦ t) ∘ swap =
        Sum.elim (fun _ : Unit ↦ t) (fun _ : Unit ↦ w t) := by
      funext i
      cases i with
      | inl _ => rfl
      | inr _ => rfl
    have heval := evalBivariateOfColumn P (w t) t
    rw [hRename, MvPolynomial.eval_rename, hSwap, ← evalSpecializeScalar] at heval
    have hs := (hp t ht).2
    rw [hs, Polynomial.eval_map] at heval
    exact heval.symm
  obtain ⟨j, Q, hQ, hQ₀⟩ := factor_trailing_power hP
  -- Use the one-variable equivalence on the constant coefficient of the normalized column.
  have hUnary : ∃ q : Polynomial ℝ, q ≠ 0 ∧ ∀ y : ℝ,
      q.eval y = MvPolynomial.eval (fun _ : Unit ↦ y) (Q.coeff 0) := by
    let e := MvPolynomial.uniqueAlgEquiv ℝ Unit
    refine ⟨e (Q.coeff 0), fun h ↦ hQ₀ (e.injective (h.trans (map_zero _).symm)), ?_⟩
    intro y
    simpa only [Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (@MvPolynomial.eval₂_const_uniqueAlgEquiv _ _ _ _ _ _ (Q.coeff 0) (RingHom.id ℝ) y)
  obtain ⟨q, hq, hEvalQ⟩ := hUnary
  obtain ⟨k, S, hS, hS₀⟩ := factor_trailing_power hq
  let R (x : ℝ × ℝ) := evalAt x.1 x.2 Q.divX
  have hR : Continuous R := by
    unfold R evalAt
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun i _ ↦
      ((Q.divX.coeff i).continuous_eval.comp
        (continuous_pi fun _ ↦ continuous_snd)).mul (continuous_fst.pow i)
  have hqRoot (t : ℝ) (ht : t ∈ Ioo 0 d) : q.eval (w t) = -(t * R (t, w t)) := by
    have h := hRoot t ht
    rw [hQ, map_mul, map_pow] at h
    have hX : evalAt t (w t) Polynomial.X = t := Polynomial.eval₂_X _ _
    rw [hX] at h
    have hZero := (mul_eq_zero.mp h).resolve_left (pow_ne_zero j ht.1.ne')
    have he := congrArg (evalAt t (w t)) (Polynomial.X_mul_divX_add Q)
    rw [map_add, map_mul, hX, hZero] at he
    have hConst : evalAt t (w t) (Polynomial.C (Q.coeff 0)) = q.eval (w t) :=
      (Polynomial.eval₂_C _ _).trans (hEvalQ _).symm
    rw [hConst] at he
    exact eq_neg_of_add_eq_zero_right he
  let D := |S.eval 0| / 2
  let M := |R (0, 0)| + 1
  have hSabs : 0 < |S.eval 0| := abs_pos.mpr ((S.coeff_zero_eq_eval_zero) ▸ hS₀)
  have hD : 0 < D := half_pos hSabs
  have hM : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hSD : ∀ᶠ t in 𝓝[>] (0 : ℝ), D < |S.eval (w t)| :=
    (((S.continuous.tendsto 0).comp hLim).abs).eventually_const_lt (half_lt_self hSabs)
  have hRM : ∀ᶠ t in 𝓝[>] (0 : ℝ), |R (t, w t)| < M :=
    (((hR.tendsto (0, 0)).comp (hid.prodMk_nhds hLim)).abs).eventually_lt_const
      (lt_add_of_pos_right _ zero_lt_one)
  have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d ∧
      D < |S.eval (w t)| ∧ |R (t, w t)| < M ∧ w t < 1 := by
    filter_upwards [Ioo_mem_nhdsGT hd.1, hSD, hRM, hLim.eventually_lt_const zero_lt_one]
      with t ht hs hr hw
    exact ⟨ht, hs, hr, hw⟩
  obtain ⟨δ, hδ, hWindow⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hSmall
  let ε : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hε : 0 < ε := inv_pos.mpr hk
  refine ⟨(M / D) ^ ε, ε, min δ d, Real.rpow_pos_of_pos (div_pos hM hD) _,
    ⟨hε, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.succ_le_succ (Nat.zero_le k)))⟩,
    ⟨lt_min hδ hd.1, (min_le_right _ _).trans hd.2⟩, fun t ht ↦ ?_⟩
  obtain ⟨htd, hDt, hMt, hw₁⟩ := hWindow ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hw₀ := hNonneg t ⟨ht.1, htd.2.trans_le hd.2⟩
  -- Bound `w ^ (k+1)` by `w ^ k`; this also covers a constant leading row.
  have hpow : w t ^ (k + 1) ≤ w t ^ k := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hw₀ _) hw₁.le
  have hAbs : w t ^ k * |S.eval (w t)| = t * |R (t, w t)| := by
    have h := congrArg abs (hqRoot t htd)
    rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul,
      abs_of_nonneg (pow_nonneg hw₀ _), abs_neg, abs_mul, abs_of_pos ht.1] at h
    exact h
  have hBound : w t ^ (k + 1) ≤ (M / D) * t := by
    have h := calc
      w t ^ (k + 1) * D ≤ w t ^ k * D := mul_le_mul_of_nonneg_right hpow hD.le
      _ ≤ w t ^ k * |S.eval (w t)| := mul_le_mul_of_nonneg_left hDt.le (pow_nonneg hw₀ _)
      _ = t * |R (t, w t)| := hAbs
      _ ≤ t * M := mul_le_mul_of_nonneg_left hMt.le ht.1.le
    rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_comm M t]
    exact h
  have h := Real.rpow_le_rpow (pow_nonneg hw₀ _) hBound hε.le
  have he : ((k + 1 : ℕ) : ℝ) * ε = 1 := mul_inv_cancel₀ hk.ne'
  rwa [← Real.rpow_natCast_mul hw₀, he, Real.rpow_one, Real.mul_rpow (div_nonneg hM.le hD.le)
    ht.1.le] at h

end Set
