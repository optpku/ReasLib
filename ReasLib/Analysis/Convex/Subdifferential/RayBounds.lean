/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.NormalFace
import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Coordinate bounds for subgradients along rays

For proper convex functions on finite-dimensional real coordinate spaces, this
module uses monotonicity of subgradients to bound individual coordinates by
comparison with subgradients at symmetric perturbations of an interior point.
These estimates give a common coordinate box for a sequence of subgradients along
a ray under the stated lower semicontinuity and directional derivative hypotheses.

Pairing any subgradient at a positive step with the ray direction gives an upper
bound for the directional derivative at the base point. The bound passes to the
limit when the selected subgradients converge.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970).
-/

public section

open scoped Topology Pointwise

/-- A convex combination with positive weight on an interior point and nonnegative
weight on a domain point stays in the interior of the effective domain. -/
theorem ReasLib.combo_mem_interior_effectiveDomain
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x z : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hz : z ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    {a b : Real} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • z + b • x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hdomConv : Convex Real domf :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hfConv
  have hxClosure : x ∈ closure domf := by
    -- Domain points are of course closure points of the domain.
    exact subset_closure (by simpa [domf] using hx)
  -- A strict convex combination of an interior point and a closure point stays interior.
  exact hdomConv.combo_interior_closure_mem_interior hz hxClosure ha hb hab

namespace ERealConvex

/-- Coordinate subgradients satisfy the two-point monotonicity inequality. -/
theorem subgradientPreimage_monotone_pairing
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ReasLib.IsJensenProperConvex f)
    {x0 x1 v0 v1 : Fin n → ℝ}
    (hv0 : v0 ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x0))
    (hv1 : v1 ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x1)) :
    0 ≤ dotProduct (x1 - x0) (v1 - v0) := by
  have hp := ReasLib.properConvexFunctionOn_univ_of_jensen f hf
  have h0 : dotProductEquiv ℝ (Fin n) v0 ∈ subgradientInequalitySet f x0 := hv0
  have h1 : dotProductEquiv ℝ (Fin n) v1 ∈ subgradientInequalitySet f x1 := hv1
  lift f x0 to ℝ using finiteAt_of_subdiff_nonempty f hp x0 ⟨_, h0⟩ with r0 hr0
  lift f x1 to ℝ using finiteAt_of_subdiff_nonempty f hp x1 ⟨_, h1⟩ with r1 hr1
  have h01 : r0 + dotProduct v0 (x1 - x0) ≤ r1 :=
    EReal.coe_le_coe_iff.mp (by
      simpa only [hr0, hr1, dotProductEquiv_apply_apply, EReal.coe_add] using h0 x1)
  have h10 : r1 + dotProduct v1 (x0 - x1) ≤ r0 :=
    EReal.coe_le_coe_iff.mp (by
      simpa only [hr0, hr1, dotProductEquiv_apply_apply, EReal.coe_add] using h1 x0)
  rw [dotProduct_comm v0, sub_dotProduct] at h01
  rw [dotProduct_comm v1, sub_dotProduct] at h10
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct]
  linarith

/-- At an interior point, the two coordinate perturbations at a common positive
radius admit supporting slopes for every coordinate. -/
theorem exists_symmetric_interior_subgradients
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {z : Fin n → Real}
    (hz : z ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∃ ρ : Real, 0 < ρ ∧
      ∃ vPlus vMinus : Fin n → Fin n → Real,
        (∀ j : Fin n,
          let e : Fin n → Real := Pi.single j (1 : Real)
          z + (ρ / 2) • e ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) ∧
            vPlus j ∈
              ((dotProductEquiv Real (Fin n)) ⁻¹'
                subgradientInequalitySet f (z + (ρ / 2) • e))) ∧
        (∀ j : Fin n,
          let e : Fin n → Real := Pi.single j (1 : Real)
          z - (ρ / 2) • e ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) ∧
            vMinus j ∈
              ((dotProductEquiv Real (Fin n)) ⁻¹'
                subgradientInequalitySet f (z - (ρ / 2) • e))) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
  let ρ := r / 2
  have hρpos : 0 < ρ := half_pos hr
  have hρball : Metric.closedBall z ρ ⊆ interior domf :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hplusData :
      ∀ j : Fin n, ∃ v : Fin n → Real,
        let e : Fin n → Real := Pi.single j (1 : Real)
        z + (ρ / 2) • e ∈ interior domf ∧
          v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
            subgradientInequalitySet f (z + (ρ / 2) • e)) := by
    intro j
    let e : Fin n → Real := Pi.single j (1 : Real)
    have hplusBall : z + (ρ / 2) • e ∈ Metric.closedBall z ρ := by
      -- The positive coordinate perturbation stays inside the common closed ball around `z`.
      change dist (z + (ρ / 2) • e) z ≤ ρ
      rw [dist_eq_norm]
      have hsub : z + (ρ / 2) • e - z = (ρ / 2) • e := by
        abel_nf
      rw [hsub]
      refine (pi_norm_le_iff_of_nonneg (x := (ρ / 2) • e) (r := ρ) hρpos.le).2 ?_
      intro k
      by_cases hk : k = j
      · subst hk
        have hhalf_nonneg : 0 ≤ ρ / 2 := by positivity
        have habs : |ρ| = ρ := abs_of_pos hρpos
        simp [e, habs]
        linarith
      · have hhalf_nonneg : 0 ≤ ρ / 2 := by positivity
        simpa [e, hk] using hρpos.le
    have hplusInt : z + (ρ / 2) • e ∈ interior domf :=
      hρball hplusBall
    rcases
        (subgradientPreimage_nonempty_bounded_of_interior
          (f := f) hf hplusInt).1 with
      ⟨v, hv⟩
    exact ⟨v, hplusInt, hv⟩
  have hminusData :
      ∀ j : Fin n, ∃ v : Fin n → Real,
        let e : Fin n → Real := Pi.single j (1 : Real)
        z - (ρ / 2) • e ∈ interior domf ∧
          v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
            subgradientInequalitySet f (z - (ρ / 2) • e)) := by
    intro j
    let e : Fin n → Real := Pi.single j (1 : Real)
    have hminusBall : z - (ρ / 2) • e ∈ Metric.closedBall z ρ := by
      -- The negative coordinate perturbation lies in the same closed ball for the same reason.
      change dist (z - (ρ / 2) • e) z ≤ ρ
      rw [dist_eq_norm]
      have hsub : z - (ρ / 2) • e - z = -((ρ / 2) • e) := by
        abel_nf
      rw [hsub, norm_neg]
      refine (pi_norm_le_iff_of_nonneg (x := (ρ / 2) • e) (r := ρ) hρpos.le).2 ?_
      intro k
      by_cases hk : k = j
      · subst hk
        have hhalf_nonneg : 0 ≤ ρ / 2 := by positivity
        have habs : |ρ| = ρ := abs_of_pos hρpos
        simp [e, habs]
        linarith
      · have hhalf_nonneg : 0 ≤ ρ / 2 := by positivity
        simpa [e, hk] using hρpos.le
    have hminusInt : z - (ρ / 2) • e ∈ interior domf :=
      hρball hminusBall
    rcases
        (subgradientPreimage_nonempty_bounded_of_interior
          (f := f) hf hminusInt).1 with
      ⟨v, hv⟩
    exact ⟨v, hminusInt, hv⟩
  choose vPlus hvPlus using hplusData
  choose vMinus hvMinus using hminusData
  refine ⟨ρ, hρpos, vPlus, vMinus, ?_, ?_⟩
  · intro j
    simpa [domf] using hvPlus j
  · intro j
    simpa [domf] using hvMinus j

/-- Along a positive ray, the derivative at the base point is bounded by the
pairing with any supporting slope at the endpoint. -/
theorem directional_le_pairing_subgradient_of_pos_step
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x u q : Fin n → Real} {s : Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hs : 0 < s)
    (hqSub :
      q ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
        subgradientInequalitySet f (x + s • u))) :
    upperDirectionalDerivativeAt f x u ≤ (((dotProduct q u : Real) : EReal)) := by
  let xs : Fin n → Real := x + s • u
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    constructor
    · exact
        mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) hx
    · exact hproper.2.2 x (by simp)
  have hqSub' :
      dotProductEquiv Real (Fin n) q ∈ subgradientInequalitySet f xs := by
    simpa [xs] using hqSub
  have hxsFinite : f xs ≠ ⊤ ∧ f xs ≠ ⊥ := by
    -- A genuine subgradient forces the point `x + s • u` to be finite.
    exact
      finiteAt_of_subdiff_nonempty
        f hproper xs ⟨dotProductEquiv Real (Fin n) q, hqSub'⟩
  have hsecLe :
      upperDirectionalDerivativeAt f x u ≤ directionalDifferenceQuotientAt f x u s := by
    rcases convex_directionalDerivative_monotone_exists_and_sublinear f hfConv x hxFinite with
      ⟨hdir, _hpos, _hconv, _hzero, _hsymm⟩
    rcases hdir u with ⟨_hmono, _htend, hsInfEq⟩
    have hQbdd :
        BddBelow ((Set.Ioi (0 : ℝ)).image fun τ : ℝ ↦ directionalDifferenceQuotientAt f x u τ) := by
      refine ⟨⊥, ?_⟩
      intro r hr
      simp at hr ⊢
    rw [hsInfEq]
    exact csInf_le hQbdd ⟨s, hs, rfl⟩
  lift f x to Real using hxFinite with xr hxr
  lift f xs to Real using hxsFinite with xsr hxsr
  have hsubReal : xr ≥ xsr + dotProduct q (x - xs) := by
    exact
      EReal.coe_le_coe_iff.mp
        (by simpa [hxr, hxsr, xs, dotProductEquiv_apply_apply, EReal.coe_add] using hqSub' x)
  have hdotEq :
      dotProduct q (x - xs) = -s * dotProduct q u := by
    -- Along the positive ray, the return displacement from `x + s • u` back to `x` is `-s • u`.
    calc
      dotProduct q (x - xs) = dotProduct q (-s • u) := by
        congr 1
        ext j
        simp [xs]
      _ = -s * dotProduct q u := by
        rw [dotProduct_smul]
        simp [smul_eq_mul, mul_comm]
  have hquotReal :
      ((xsr - xr) / s) ≤ dotProduct q u := by
    rw [hdotEq] at hsubReal
    have hmul : xsr - xr ≤ s * dotProduct q u := by
      nlinarith
    have hmul' : xsr - xr ≤ dotProduct q u * s := by
      simpa [mul_comm] using hmul
    exact (div_le_iff₀ hs).2 hmul'
  have hdqEq :
      directionalDifferenceQuotientAt f x u s = (((xsr - xr) / s : Real) : EReal) := by
    -- Evaluating the quotient at the step reaching `x + s • u` gives the usual secant slope.
    have hstep : x + s • u = xs := rfl
    simp [directionalDifferenceQuotientAt, hstep, hxr, hxsr, div_eq_mul_inv, EReal.coe_inv]
  have hquotLe :
      directionalDifferenceQuotientAt f x u s ≤ (((dotProduct q u : Real) : EReal)) := by
    simpa [hdqEq] using
      (show (((xsr - xr) / s : Real) : EReal) ≤ (((dotProduct q u : Real) : EReal)) by
        exact_mod_cast hquotReal)
  exact le_trans hsecLe hquotLe

/-- Supporting slopes along a ray satisfy two-sided coordinate bounds in terms
of the slopes at the two perturbed comparison points. -/
theorem subgradient_coordinate_bounds_of_ray
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x u : Fin n → Real} {t s ρ d : Real}
    {q vPlus vMinus : Fin n → Real} {j : Fin n}
    (hρpos : 0 < ρ) (hsPos : 0 < s) (hsLe : s ≤ t)
    (hqPairLower : d ≤ dotProduct q u)
    (hqSub :
      q ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (x + s • u)))
    (hvPlus :
      let e : Fin n → Real := Pi.single j (1 : Real)
      vPlus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (x + t • u + (ρ / 2) • e)))
    (hvMinus :
      let e : Fin n → Real := Pi.single j (1 : Real)
      vMinus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (x + t • u - (ρ / 2) • e))) :
    let BPlus := (2 / ρ) * t * (|dotProduct u vPlus| + |d|)
    let BMinus := (2 / ρ) * t * (|dotProduct u vMinus| + |d|)
    vMinus j - BMinus ≤ q j ∧ q j ≤ vPlus j + BPlus := by
  let e : Fin n → Real := Pi.single j (1 : Real)
  let BPlus : Real := (2 / ρ) * t * (|dotProduct u vPlus| + |d|)
  let BMinus : Real := (2 / ρ) * t * (|dotProduct u vMinus| + |d|)
  have htsNonneg : 0 ≤ t - s := sub_nonneg.mpr hsLe
  have htsLe : t - s ≤ t := by linarith
  have htNonneg : 0 ≤ t := le_trans hsPos.le hsLe
  have hρhalfPos : 0 < ρ / 2 := by positivity
  have hBPlusNonneg : 0 ≤ |dotProduct u vPlus| + |d| := by positivity
  have hBMinusNonneg : 0 ≤ |dotProduct u vMinus| + |d| := by positivity
  have hpairLowerComm : d ≤ dotProduct u q := by
    simpa [dotProduct_comm] using hqPairLower
  have hqSub' :
      q ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f (x + s • u)) := hqSub
  have hvPlus' :
      vPlus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (x + t • u + (ρ / 2) • e)) := by
    simpa [e] using hvPlus
  have hvMinus' :
      vMinus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (x + t • u - (ρ / 2) • e)) := by
    simpa [e] using hvMinus
  have hmonoPlus :=
    subgradientPreimage_monotone_pairing
      (f := f) hf hqSub' hvPlus'
  have hmonoMinus :=
    subgradientPreimage_monotone_pairing
      (f := f) hf hqSub' hvMinus'
  have hplusRewrite :
      0 ≤
        (t - s) * (dotProduct u vPlus - dotProduct u q) + (ρ / 2) * (vPlus j - q j) := by
    have hdisp :
        x + t • u + (ρ / 2) • e - (x + s • u) = (t - s) • u + (ρ / 2) • e := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [e]
        ring
      · simp [e, hk]
        ring
    calc
      0 ≤ dotProduct ((t - s) • u + (ρ / 2) • e) (vPlus - q) := by
            simpa [hdisp] using hmonoPlus
      _ =
          (t - s) * (dotProduct u vPlus - dotProduct u q) +
            (ρ / 2) * (vPlus j - q j) := by
            simp [e, dotProduct_add, smul_dotProduct, sub_eq_add_neg]
            ring
  have hminusRewrite :
      0 ≤
        (t - s) * (dotProduct u vMinus - dotProduct u q) - (ρ / 2) * (vMinus j - q j) := by
    have hdisp :
        x + t • u - (ρ / 2) • e - (x + s • u) = (t - s) • u - (ρ / 2) • e := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [e]
        ring
      · simp [e, hk]
        ring
    calc
      0 ≤ dotProduct ((t - s) • u - (ρ / 2) • e) (vMinus - q) := by
            simpa [hdisp] using hmonoMinus
      _ =
          (t - s) * (dotProduct u vMinus - dotProduct u q) -
            (ρ / 2) * (vMinus j - q j) := by
            simp [e, smul_dotProduct, sub_eq_add_neg]
            ring
  have hplusTermBound :
      (t - s) * (dotProduct u vPlus - dotProduct u q) ≤
        t * (|dotProduct u vPlus| + |d|) := by
    have hraw :
        dotProduct u vPlus - dotProduct u q ≤ |dotProduct u vPlus| + |d| := by
      have hstep : dotProduct u vPlus - dotProduct u q ≤ dotProduct u vPlus - d := by
        linarith
      have hplusAbs : dotProduct u vPlus ≤ |dotProduct u vPlus| := le_abs_self _
      have hdAbs : -d ≤ |d| := by simpa using neg_le_abs d
      linarith
    have hmul :
        (t - s) * (dotProduct u vPlus - dotProduct u q) ≤
          (t - s) * (|dotProduct u vPlus| + |d|) :=
      mul_le_mul_of_nonneg_left hraw htsNonneg
    exact le_trans hmul (mul_le_mul_of_nonneg_right htsLe hBPlusNonneg)
  have hminusTermBound :
      (t - s) * (dotProduct u vMinus - dotProduct u q) ≤
        t * (|dotProduct u vMinus| + |d|) := by
    have hraw :
        dotProduct u vMinus - dotProduct u q ≤ |dotProduct u vMinus| + |d| := by
      have hstep : dotProduct u vMinus - dotProduct u q ≤ dotProduct u vMinus - d := by
        linarith
      have hminusAbs : dotProduct u vMinus ≤ |dotProduct u vMinus| := le_abs_self _
      have hdAbs : -d ≤ |d| := by simpa using neg_le_abs d
      linarith
    have hmul :
        (t - s) * (dotProduct u vMinus - dotProduct u q) ≤
          (t - s) * (|dotProduct u vMinus| + |d|) :=
      mul_le_mul_of_nonneg_left hraw htsNonneg
    exact le_trans hmul (mul_le_mul_of_nonneg_right htsLe hBMinusNonneg)
  have hupperScaled :
      (ρ / 2) * (q j - vPlus j) ≤ t * (|dotProduct u vPlus| + |d|) := by
    linarith
  have hlowerScaled :
      (ρ / 2) * (vMinus j - q j) ≤ t * (|dotProduct u vMinus| + |d|) := by
    linarith
  have hupper :
      q j ≤ vPlus j + BPlus := by
    have hdiv :
        q j - vPlus j ≤ t * (|dotProduct u vPlus| + |d|) / (ρ / 2) := by
      exact (le_div_iff₀ hρhalfPos).2 (by simpa [mul_comm] using hupperScaled)
    have hdiv' :
        q j - vPlus j ≤ BPlus := by
      simpa [BPlus, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    linarith
  have hlower :
      vMinus j - BMinus ≤ q j := by
    have hdiv :
        vMinus j - q j ≤ t * (|dotProduct u vMinus| + |d|) / (ρ / 2) := by
      exact (le_div_iff₀ hρhalfPos).2 (by simpa [mul_comm] using hlowerScaled)
    have hdiv' :
        vMinus j - q j ≤ BMinus := by
      simpa [BMinus, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    linarith
  exact ⟨hlower, hupper⟩

/-- For a lower semicontinuous proper convex function, symmetric interior comparison points
around the ray endpoint give a common coordinate box for the selected subgradients
along the ray when the derivative at the base point is above negative infinity. -/
theorem exists_coordinate_bounds_of_subgradient_ray
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x u : Fin n → Real} {t ρ : Real}
    (_hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (_ht : 0 < t)
    (hxtuInt : x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hdirNeBot : upperDirectionalDerivativeAt f x u ≠ ⊥)
    (hρpos : 0 < ρ)
    (hplusInt :
      ∀ j : Fin n,
        let e : Fin n → Real := Pi.single j (1 : Real)
        x + t • u + (ρ / 2) • e ∈
          interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hminusInt :
      ∀ j : Fin n,
        let e : Fin n → Real := Pi.single j (1 : Real)
        x + t • u - (ρ / 2) • e ∈
          interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    {qSeq : ℕ → Fin n → Real}
    (hqSeqSub :
      ∀ i : ℕ,
        let xi := x + (t / ((i : Real) + 1)) • u
        qSeq i ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f xi))
    (hqSeqPair :
      ∀ i : ℕ,
        upperDirectionalDerivativeAt f (x + (t / ((i : Real) + 1)) • u) u =
          (((dotProduct (qSeq i) u : Real) : EReal))) :
    ∃ M : Fin n → Real, ∀ i : ℕ, ∀ j : Fin n, |qSeq i j| ≤ M j := by
  let z : Fin n → Real := x + t • u
  have hdirLePair :
      ∀ i : ℕ,
        upperDirectionalDerivativeAt f x u ≤ (((dotProduct (qSeq i) u : Real) : EReal)) := by
    intro i
    let s : Real := t / ((i : Real) + 1)
    have hsPos : 0 < s := by
      dsimp [s]
      positivity
    -- Every selected interior realizer lies at a positive step on the admissible ray.
    simpa [s] using
      ERealConvex.directional_le_pairing_subgradient_of_pos_step
        (f := f) hf _hx hsPos (hqSeqSub i)
  have hdirNeTop : upperDirectionalDerivativeAt f x u ≠ ⊤ := by
    have hfiniteLe := hdirLePair 0
    intro htop
    have : (⊤ : EReal) ≤ (((dotProduct (qSeq 0) u : Real) : EReal)) := by
      simpa [htop] using hfiniteLe
    have htopCoe : (((dotProduct (qSeq 0) u : Real) : EReal)) = ⊤ := top_le_iff.mp this
    simpa using htopCoe
  lift upperDirectionalDerivativeAt f x u to Real using ⟨hdirNeTop, hdirNeBot⟩ with d hd
  have hpairLower :
      ∀ i : ℕ, d ≤ dotProduct (qSeq i) u := by
    intro i
    have hpairLowerE :
        (((d : Real) : EReal)) ≤ (((dotProduct (qSeq i) u : Real) : EReal)) := by
      simpa [hd] using hdirLePair i
    exact_mod_cast hpairLowerE
  have hplusData :
      ∀ j : Fin n, ∃ v : Fin n → Real,
        let e : Fin n → Real := Pi.single j (1 : Real)
        v ∈
          ((dotProductEquiv Real (Fin n)) ⁻¹'
            subgradientInequalitySet f (z + (ρ / 2) • e)) := by
    intro j
    have hzjInt :
        let e : Fin n → Real := Pi.single j (1 : Real)
        z + (ρ / 2) • e ∈
          interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      simpa [z] using hplusInt j
    rcases
        (ERealConvex.subgradientPreimage_nonempty_bounded_of_interior
          (f := f) hf hzjInt).1 with
      ⟨v, hv⟩
    exact ⟨v, hv⟩
  have hminusData :
      ∀ j : Fin n, ∃ v : Fin n → Real,
        let e : Fin n → Real := Pi.single j (1 : Real)
        v ∈
          ((dotProductEquiv Real (Fin n)) ⁻¹'
            subgradientInequalitySet f (z - (ρ / 2) • e)) := by
    intro j
    have hzjInt :
        let e : Fin n → Real := Pi.single j (1 : Real)
        z - (ρ / 2) • e ∈
          interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      simpa [z] using hminusInt j
    rcases
        (ERealConvex.subgradientPreimage_nonempty_bounded_of_interior
          (f := f) hf hzjInt).1 with
      ⟨v, hv⟩
    exact ⟨v, hv⟩
  choose vPlus hvPlus using hplusData
  choose vMinus hvMinus using hminusData
  let upper (j : Fin n) := vPlus j j + (2 / ρ) * t * (|dotProduct u (vPlus j)| + |d|)
  let lower (j : Fin n) := vMinus j j - (2 / ρ) * t * (|dotProduct u (vMinus j)| + |d|)
  let M (j : Fin n) := max |upper j| |lower j|
  refine ⟨M, ?_⟩
  intro i j
  let s : Real := t / ((i : Real) + 1)
  have hsPos : 0 < s := by
    dsimp [s]
    positivity
  have hsLe : s ≤ t := by
    dsimp [s]
    have hdiv :
        t / ((i : Real) + 1) ≤ t / (1 : Real) := by
      have hdenGe : (1 : Real) ≤ (i : Real) + 1 := by
        have hiNonneg : (0 : Real) ≤ (i : Real) := by
          exact_mod_cast Nat.zero_le i
        linarith
      exact div_le_div_of_nonneg_left _ht.le (by norm_num) hdenGe
    simpa using hdiv
  have hcoordBounds :=
    ERealConvex.subgradient_coordinate_bounds_of_ray
      (f := f) hf (j := j) hρpos hsPos hsLe (hpairLower i) (hqSeqSub i)
      (hvPlus := by
        simpa [z] using hvPlus j)
      (hvMinus := by
        simpa [z] using hvMinus j)
  obtain ⟨hLower, hUpper⟩ : lower j ≤ qSeq i j ∧ qSeq i j ≤ upper j := hcoordBounds
  exact abs_le.mpr
    ⟨(neg_le_neg (le_max_right |upper j| |lower j|)).trans ((neg_abs_le _).trans hLower),
      hUpper.trans ((le_abs_self _).trans (le_max_left _ _))⟩

/-- The upper directional derivative at an effective-domain point is bounded above by the
pairing with any subsequential limit of supporting slopes along a positive ray. -/
theorem directional_le_pairing_limit_of_subgradient_ray
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x u : Fin n → Real} {t : Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (ht : 0 < t)
    (qSeq : ℕ → Fin n → Real) (φ : ℕ → ℕ) (q : Fin n → Real)
    (_hφ : StrictMono φ)
    (hqSub :
      ∀ i : ℕ,
        let xi := x + (t / ((i : Real) + 1)) • u
        dotProductEquiv Real (Fin n) (qSeq i) ∈ subgradientInequalitySet f xi)
    (hqTendsto : Filter.Tendsto (fun k : ℕ => qSeq (φ k)) Filter.atTop (nhds q)) :
    upperDirectionalDerivativeAt f x u ≤ (((dotProduct q u : Real) : EReal)) := by
  have hpairTendsto :
      Filter.Tendsto
        (fun k : ℕ => (((dotProduct (qSeq (φ k)) u : Real) : EReal)))
        Filter.atTop (nhds (((dotProduct q u : Real) : EReal))) := by
    -- Continuity of the dot product and of the real embedding into `EReal` transports the vector
    -- convergence to convergence of the scalar pairings.
    have hrealTendsto :
        Filter.Tendsto (fun k : ℕ => dotProduct (qSeq (φ k)) u) Filter.atTop
          (nhds (dotProduct q u)) := by
      simpa only [Function.comp_def, dotProductEquiv_apply_apply, dotProduct_comm] using
        (((dotProductEquiv Real (Fin n) u).continuous_of_finiteDimensional.continuousAt.tendsto).comp
          hqTendsto)
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hrealTendsto
  have hlowerEach :
      ∀ k : ℕ,
        upperDirectionalDerivativeAt f x u ≤
          (((dotProduct (qSeq (φ k)) u : Real) : EReal)) := by
    intro k
    have hs : 0 < t / ((φ k : Real) + 1) := by positivity
    exact ERealConvex.directional_le_pairing_subgradient_of_pos_step f hf hx hs (hqSub (φ k))
  exact isClosed_Ici.mem_of_tendsto hpairTendsto (Filter.Eventually.of_forall hlowerEach)

/-- A bound on the absolute pairing with the displacement `z - x` gives two-sided bounds
on a coordinate of a supporting slope at `x`, using supporting slopes at the symmetric
coordinate perturbations of `z`. -/
theorem subgradient_coordinate_bounds_of_abs_pairing
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x z q vPlus vMinus : Fin n → Real} {ρ B : Real} {j : Fin n}
    (hρpos : 0 < ρ)
    (hqPairAbs : |dotProduct (z - x) q| ≤ B)
    (hqSub :
      q ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x))
    (hvPlus :
      let e : Fin n → Real := Pi.single j (1 : Real)
      vPlus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (z + (ρ / 2) • e)))
    (hvMinus :
      let e : Fin n → Real := Pi.single j (1 : Real)
      vMinus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (z - (ρ / 2) • e))) :
    let BPlus := (2 / ρ) * (|dotProduct (z - x) vPlus| + B)
    let BMinus := (2 / ρ) * (|dotProduct (z - x) vMinus| + B)
    vMinus j - BMinus ≤ q j ∧ q j ≤ vPlus j + BPlus := by
  let e : Fin n → Real := Pi.single j (1 : Real)
  let BPlus : Real := (2 / ρ) * (|dotProduct (z - x) vPlus| + B)
  let BMinus : Real := (2 / ρ) * (|dotProduct (z - x) vMinus| + B)
  have hρhalfPos : 0 < ρ / 2 := by
    positivity
  have hBnonneg : 0 ≤ B := by
    exact le_trans (abs_nonneg (dotProduct (z - x) q)) hqPairAbs
  have hvPlus' :
      vPlus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (z + (ρ / 2) • e)) := by
    simpa [e] using hvPlus
  have hvMinus' :
      vMinus ∈
        ((dotProductEquiv Real (Fin n)) ⁻¹'
          subgradientInequalitySet f (z - (ρ / 2) • e)) := by
    simpa [e] using hvMinus
  have hmonoPlus :=
    ERealConvex.subgradientPreimage_monotone_pairing
      (f := f) hf hqSub hvPlus'
  have hmonoMinus :=
    ERealConvex.subgradientPreimage_monotone_pairing
      (f := f) hf hqSub hvMinus'
  have hplusRewrite :
      0 ≤ dotProduct (z - x) (vPlus - q) + (ρ / 2) * (vPlus j - q j) := by
    have hdisp :
        z + (ρ / 2) • e - x = (z - x) + (ρ / 2) • e := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [e]
        ring
      · simp [e, hk]
    calc
      0 ≤ dotProduct ((z - x) + (ρ / 2) • e) (vPlus - q) := by
        simpa [hdisp] using hmonoPlus
      _ = dotProduct (z - x) (vPlus - q) + (ρ / 2) * (vPlus j - q j) := by
        simp [e, dotProduct_add, smul_dotProduct, sub_eq_add_neg]
        ring
  have hminusRewrite :
      0 ≤ dotProduct (z - x) (vMinus - q) - (ρ / 2) * (vMinus j - q j) := by
    have hdisp :
        z - (ρ / 2) • e - x = (z - x) - (ρ / 2) • e := by
      ext k
      by_cases hk : k = j
      · subst hk
        simp [e]
        ring
      · simp [e, hk]
    calc
      0 ≤ dotProduct ((z - x) - (ρ / 2) • e) (vMinus - q) := by
        simpa [hdisp] using hmonoMinus
      _ = dotProduct (z - x) (vMinus - q) - (ρ / 2) * (vMinus j - q j) := by
        simp [e, smul_dotProduct, sub_eq_add_neg]
        ring
  have hpairLower : -B ≤ dotProduct (z - x) q := by
    have hpairBounds :
        -B ≤ dotProduct (z - x) q ∧ dotProduct (z - x) q ≤ B := by
      simpa [abs_le] using hqPairAbs
    exact hpairBounds.1
  have hplusTermBound :
      dotProduct (z - x) (vPlus - q) ≤ |dotProduct (z - x) vPlus| + B := by
    have hvPlusAbs : dotProduct (z - x) vPlus ≤ |dotProduct (z - x) vPlus| := le_abs_self _
    have hraw :
        dotProduct (z - x) vPlus - dotProduct (z - x) q ≤
          |dotProduct (z - x) vPlus| + B := by
      linarith
    simpa [dotProduct_sub] using hraw
  have hminusTermBound :
      dotProduct (z - x) (vMinus - q) ≤ |dotProduct (z - x) vMinus| + B := by
    have hvMinusAbs : dotProduct (z - x) vMinus ≤ |dotProduct (z - x) vMinus| := le_abs_self _
    have hraw :
        dotProduct (z - x) vMinus - dotProduct (z - x) q ≤
          |dotProduct (z - x) vMinus| + B := by
      linarith
    simpa [dotProduct_sub] using hraw
  have hupperScaled :
      (ρ / 2) * (q j - vPlus j) ≤ |dotProduct (z - x) vPlus| + B := by
    linarith
  have hlowerScaled :
      (ρ / 2) * (vMinus j - q j) ≤ |dotProduct (z - x) vMinus| + B := by
    linarith
  have hupper :
      q j ≤ vPlus j + BPlus := by
    have hdiv :
        q j - vPlus j ≤ (|dotProduct (z - x) vPlus| + B) / (ρ / 2) := by
      exact (le_div_iff₀ hρhalfPos).2 (by simpa [mul_comm] using hupperScaled)
    have hdiv' :
        q j - vPlus j ≤ BPlus := by
      simpa [BPlus, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    linarith
  have hlower :
      vMinus j - BMinus ≤ q j := by
    have hdiv :
        vMinus j - q j ≤ (|dotProduct (z - x) vMinus| + B) / (ρ / 2) := by
      exact (le_div_iff₀ hρhalfPos).2 (by simpa [mul_comm] using hlowerScaled)
    have hdiv' :
        vMinus j - q j ≤ BMinus := by
      simpa [BMinus, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    linarith
  exact ⟨hlower, hupper⟩

end ERealConvex
