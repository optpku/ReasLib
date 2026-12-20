/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.NormPolar
public import ReasLib.Analysis.Convex.Gauge.Power
import ReasLib.Analysis.Convex.Conjugate.CoordinatePower
import ReasLib.Data.Real.Sign
import ReasLib.Analysis.Convex.FunctionOn
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.Convex.Gauge.PolarEpigraph

/-!
# Coordinate norms and their polar gauges

On finite real coordinate spaces, the support functions of the ℓ∞ and ℓ₁ unit
balls are the ℓ₁ and ℓ∞ norms, respectively. The same norms are polar to one
another as extended-real gauges. For conjugate exponents p and q with p > 1,
the coordinate ℓp and ℓq norms are closed norm gauges and are polar to one
another.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix

/-- The coordinate sup norm coerced to `EReal`, given by the maximum absolute coordinate
in positive dimension and zero in dimension zero. -/
@[expose] noncomputable def linftyNormEReal {n : ℕ} (x : Fin n → ℝ) : EReal :=
  ((‖x‖ : ℝ) : EReal)

/-- The coordinate ℓ₁ norm, given by the real sum of absolute coordinates coerced to `EReal`. -/
@[expose] noncomputable def l1NormEReal {n : ℕ} (x : Fin n → ℝ) : EReal :=
  ((∑ i, |x i|) : ℝ)

/-- The support function of the `ℓ∞` unit ball is the `ℓ1` norm. -/
theorem SupportFunction.coordinate_linftyUnitBall {n : ℕ} :
    let C : Set (Fin n → ℝ) := {x | (‖x‖ : ℝ) ≤ 1};
    SupportFunction.coordinate C = l1NormEReal (n := n) := by
  classical
  intro C
  funext xStar
  apply le_antisymm
  · refine (SupportFunction.coordinate_le_coe_iff C xStar (∑ i, |xStar i|)).2 ?_
    intro x hx
    have hxnorm : ‖x‖ ≤ (1 : ℝ) := by
      simpa [C] using hx
    have hxi : ∀ i, |x i| ≤ (1 : ℝ) := by
      have h :=
        (pi_norm_le_iff_of_nonneg (x := x) (r := (1 : ℝ)) (by norm_num)).1 hxnorm
      intro i
      have h' : ‖x i‖ ≤ (1 : ℝ) := h i
      simpa [Real.norm_eq_abs] using h'
    calc
      dotProduct x xStar = ∑ i, x i * xStar i := by simp [dotProduct]
      _ ≤ ∑ i, |x i * xStar i| := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact le_abs_self _
      _ = ∑ i, |x i| * |xStar i| := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [abs_mul]
      _ ≤ ∑ i, |xStar i| := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hxi' : |x i| ≤ 1 := hxi i
        have hnonneg : 0 ≤ |xStar i| := abs_nonneg _
        have hle : |x i| * |xStar i| ≤ (1 : ℝ) * |xStar i| :=
          mul_le_mul_of_nonneg_right hxi' hnonneg
        simpa using hle
  · let x : Fin n → ℝ := fun i => Real.sign (xStar i)
    have hxmem : x ∈ C := by
      have hxcomp : ∀ i, ‖x i‖ ≤ (1 : ℝ) := by
        intro i
        have : |Real.sign (xStar i)| ≤ (1 : ℝ) := Real.abs_sign_le_one (xStar i)
        simpa [x, Real.norm_eq_abs] using this
      have hxnorm : ‖x‖ ≤ (1 : ℝ) :=
        (pi_norm_le_iff_of_nonneg (x := x) (r := (1 : ℝ)) (by norm_num)).2 hxcomp
      simpa [C] using hxnorm
    have hdot : dotProduct x xStar = ∑ i, |xStar i| := by
      simp [dotProduct, x, real_sign_mul_self_eq_abs]
    have hxle : ((∑ i, |xStar i| : ℝ) : EReal) ≤ SupportFunction.coordinate C xStar := by
      simpa [hdot] using (SupportFunction.coe_dotProduct_le_coordinate (p := xStar) hxmem)
    simpa [l1NormEReal] using hxle

/-- The support function of the `ℓ1` unit ball is the `ℓ∞` norm. -/
theorem SupportFunction.coordinate_l1UnitBall {n : ℕ} :
    let C : Set (Fin n → ℝ) := {x | (∑ i, |x i|) ≤ 1};
    SupportFunction.coordinate C = linftyNormEReal (n := n) := by
  classical
  cases n with
  | zero =>
      intro C
      funext xStar
      have hC0 : (0 : Fin 0 → ℝ) ∈ C := by
        simp [C]
      have hsupp : SupportFunction.coordinate C xStar = (0 : EReal) := by
        apply le_antisymm
        · refine (SupportFunction.coordinate_le_coe_iff C xStar (0)).2 ?_
          intro x hx
          simp [dotProduct]
        · simpa [dotProduct] using (SupportFunction.coe_dotProduct_le_coordinate (p := xStar) hC0)
      have hnorm : linftyNormEReal (n := 0) xStar = (0 : EReal) := by
        have hx : xStar = 0 := Subsingleton.elim _ _
        simp [linftyNormEReal, hx]
      simp [hsupp, hnorm]
  | succ n =>
      intro C
      funext xStar
      apply le_antisymm
      · refine (SupportFunction.coordinate_le_coe_iff C xStar (‖xStar‖)).2 ?_
        intro x hx
        have hxsum : ∑ i, |x i| ≤ (1 : ℝ) := by
          simpa [C] using hx
        have hxi : ∀ i, |xStar i| ≤ ‖xStar‖ := by
          intro i
          have h := norm_le_pi_norm (f := xStar) i
          simpa [Real.norm_eq_abs] using h
        calc
          dotProduct x xStar = ∑ i, x i * xStar i := by simp [dotProduct]
          _ ≤ ∑ i, |x i * xStar i| := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact le_abs_self _
          _ = ∑ i, |x i| * |xStar i| := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [abs_mul]
          _ ≤ ∑ i, |x i| * ‖xStar‖ := by
            refine Finset.sum_le_sum ?_
            intro i hi
            have hxi' : |xStar i| ≤ ‖xStar‖ := hxi i
            have hxnonneg : 0 ≤ |x i| := abs_nonneg _
            have hle : |x i| * |xStar i| ≤ |x i| * ‖xStar‖ :=
              mul_le_mul_of_nonneg_left hxi' hxnonneg
            simpa [mul_comm, mul_left_comm, mul_assoc] using hle
          _ = ‖xStar‖ * ∑ i, |x i| := by
            calc
              ∑ i, |x i| * ‖xStar‖ = ∑ i, ‖xStar‖ * |x i| := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_comm]
              _ = ‖xStar‖ * ∑ i, |x i| := by
                symm
                simp [Finset.mul_sum]
          _ ≤ ‖xStar‖ := by
            have hnonneg : 0 ≤ ‖xStar‖ := norm_nonneg _
            have hle : ‖xStar‖ * (∑ i, |x i|) ≤ ‖xStar‖ * 1 :=
              mul_le_mul_of_nonneg_left hxsum hnonneg
            simpa using hle
      · have hne : (Finset.univ : Finset (Fin (Nat.succ n))).Nonempty := by
          exact ⟨0, by simp⟩
        set f : Fin (Nat.succ n) → NNReal := fun i => ‖xStar i‖₊
        rcases Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (Nat.succ n)))) hne f with
          ⟨i0, hi0, hsup⟩
        have hnorm : ‖xStar‖ = (f i0 : ℝ) := by
          have hnorm0 : ‖xStar‖ = ((Finset.univ.sup f : NNReal) : ℝ) := by
            simpa [f] using (Pi.norm_def (f := xStar))
          simpa [hsup] using hnorm0
        let x : Fin (Nat.succ n) → ℝ := fun i => if i = i0 then Real.sign (xStar i0) else 0
        have hxsum : ∑ i, |x i| = |Real.sign (xStar i0)| := by
          classical
          have hxsum' :
              ∑ i ∈ (Finset.univ : Finset (Fin (Nat.succ n))), |x i| = |x i0| := by
            refine Finset.sum_eq_single i0 ?_ ?_
            · intro i hi hne
              simp [x, hne]
            · intro hne
              exact (hne (Finset.mem_univ i0)).elim
          simp [x, hxsum']
        have hxmem : x ∈ C := by
          have hsign_le : |Real.sign (xStar i0)| ≤ (1 : ℝ) := Real.abs_sign_le_one (xStar i0)
          have hxle : ∑ i, |x i| ≤ (1 : ℝ) := by
            simpa [hxsum] using hsign_le
          simpa [C] using hxle
        have hdot : dotProduct x xStar = |xStar i0| := by
          classical
          have hsum' : ∑ i, x i * xStar i = Real.sign (xStar i0) * xStar i0 := by
            simp [x]
          have hdot' : dotProduct x xStar = Real.sign (xStar i0) * xStar i0 := by
            simpa [dotProduct] using hsum'
          simpa [real_sign_mul_self_eq_abs] using hdot'
        have hnorm' : ‖xStar‖ = |xStar i0| := by
          calc
            ‖xStar‖ = (f i0 : ℝ) := hnorm
            _ = ‖xStar i0‖ := by simp [f]
            _ = |xStar i0| := by simp [Real.norm_eq_abs]
        have hxle : ((‖xStar‖ : ℝ) : EReal) ≤ SupportFunction.coordinate C xStar := by
          simpa [hdot, hnorm'] using (SupportFunction.coe_dotProduct_le_coordinate (p := xStar) hxmem)
        simpa [linftyNormEReal] using hxle

/-- The coerced coordinate sup norm is a norm gauge. -/
theorem isNormGauge_linftyNormEReal {n : ℕ} : IsNormGauge (linftyNormEReal (n := n)) := by
  have hconv :
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) (linftyNormEReal (n := n)) := by
    have hconv' :
        ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) (fun x : Fin n → ℝ => ‖x‖) := by
      simpa using (convexOn_norm (s := (Set.univ : Set (Fin n → ℝ))) (hs := convex_univ))
    change ConvexFunctionOn Set.univ (fun x : Fin n → ℝ => (‖x‖ : EReal))
    exact convexFunctionOn_of_convexOn_real hconv'
  have hnonneg : ∀ x, (0 : EReal) ≤ linftyNormEReal (n := n) x := by
    intro x
    simp [linftyNormEReal, norm_nonneg]
  have hhom :
      ∀ x (r : ℝ), 0 ≤ r →
        linftyNormEReal (n := n) (r • x) = (r : EReal) * linftyNormEReal (n := n) x := by
    intro x r hr
    simp [linftyNormEReal, norm_smul, abs_of_nonneg hr, EReal.coe_mul]
  have hzero : linftyNormEReal (n := n) (0 : Fin n → ℝ) = 0 := by
    simp [linftyNormEReal]
  have hGauge : IsGauge (linftyNormEReal (n := n)) := ⟨hconv, hnonneg, hhom, hzero⟩
  refine ⟨hGauge, ?_, ?_, ?_⟩
  · intro x
    simp [linftyNormEReal]
  · intro x
    simp [linftyNormEReal, norm_neg]
  · intro x hx0
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    simpa [linftyNormEReal] using (EReal.coe_lt_coe_iff.2 hxpos)

/-- The polar of the coerced coordinate sup norm is the coordinate ℓ₁ norm. -/
theorem polarGauge_linftyNormEReal {n : ℕ} :
    polarGauge (linftyNormEReal (n := n)) = l1NormEReal (n := n) := by
  classical
  have hk : IsNormGauge (linftyNormEReal (n := n)) := isNormGauge_linftyNormEReal (n := n)
  have hpol :
      polarGauge (linftyNormEReal (n := n)) =
        SupportFunction.coordinate {x : Fin n → ℝ | linftyNormEReal (n := n) x ≤ (1 : EReal)} :=
    IsNormGauge.polarGauge_eq_coordinateSupport (k := linftyNormEReal (n := n)) hk
  have hsupport :
      SupportFunction.coordinate {x : Fin n → ℝ | linftyNormEReal (n := n) x ≤ (1 : EReal)} =
        l1NormEReal (n := n) := by
    have hset :
        {x : Fin n → ℝ | linftyNormEReal (n := n) x ≤ (1 : EReal)} =
          {x : Fin n → ℝ | ‖x‖ ≤ (1 : ℝ)} := by
      ext x
      change ((‖x‖ : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ↔ ‖x‖ ≤ (1 : ℝ)
      simpa using
        (EReal.coe_le_coe_iff :
          ((‖x‖ : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ↔ ‖x‖ ≤ (1 : ℝ))
    simpa [hset] using (SupportFunction.coordinate_linftyUnitBall (n := n))
  simpa [hpol] using hsupport

/-- The polar of the coordinate ℓ₁ norm is the coerced coordinate sup norm. -/
theorem polarGauge_l1NormEReal {n : ℕ} : polarGauge (l1NormEReal (n := n)) = linftyNormEReal := by
  classical
  have hk : IsNormGauge (linftyNormEReal (n := n)) := isNormGauge_linftyNormEReal (n := n)
  have hl1 : IsNormGauge (l1NormEReal (n := n)) := by
    simpa [polarGauge_linftyNormEReal (n := n)] using
      (IsNormGauge.polarGauge (k := linftyNormEReal (n := n)) hk)
  have hpol :
      polarGauge (l1NormEReal (n := n)) =
        SupportFunction.coordinate {x : Fin n → ℝ | l1NormEReal (n := n) x ≤ (1 : EReal)} :=
    IsNormGauge.polarGauge_eq_coordinateSupport (k := l1NormEReal (n := n)) hl1
  have hsupport :
      SupportFunction.coordinate {x : Fin n → ℝ | l1NormEReal (n := n) x ≤ (1 : EReal)} =
        linftyNormEReal (n := n) := by
    have hset :
        {x : Fin n → ℝ | l1NormEReal (n := n) x ≤ (1 : EReal)} =
          {x : Fin n → ℝ | (∑ i, |x i|) ≤ (1 : ℝ)} := by
      ext x
      change ((∑ i, |x i| : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ↔ ∑ i, |x i| ≤ (1 : ℝ)
      simpa using
        (EReal.coe_le_coe_iff :
          ((∑ i, |x i| : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) ↔ ∑ i, |x i| ≤ (1 : ℝ))
    simpa [hset] using (SupportFunction.coordinate_l1UnitBall (n := n))
  simpa [hpol] using hsupport

/-- The extended-real coordinate ℓᵖ formula is the real `1 / p` power of the sum
of the `p`-th powers of the absolute coordinates, for any real `p`. -/
@[expose] noncomputable def lpNormEReal {n : ℕ} (p : ℝ) (x : Fin n → ℝ) : EReal :=
  ((Real.rpow (∑ i : Fin n, Real.rpow (|x i|) p) (1 / p) : ℝ) : EReal)

/-- The coordinate ℓᵖ formula equals the extended-real power `phiPow (1 / p)`
of the sum of the `p`-th powers of the absolute coordinates. -/
lemma lpNormEReal_eq_phiPow_sum {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNormEReal (n := n) p x =
      phiPow (1 / p) ((∑ i : Fin n, Real.rpow (|x i|) p : ℝ) : EReal) := by
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, Real.rpow (|x i|) p := by
    refine Finset.sum_nonneg ?_
    intro i hi
    exact Real.rpow_nonneg (abs_nonneg (x i)) p
  have hmax :
      max (∑ i : Fin n, Real.rpow (|x i|) p) 0 =
        ∑ i : Fin n, Real.rpow (|x i|) p := by
    exact max_eq_left hsum_nonneg
  calc
    lpNormEReal (n := n) p x =
        ((Real.rpow (∑ i : Fin n, Real.rpow (|x i|) p) (1 / p) : ℝ) : EReal) := by
      simp [lpNormEReal]
    _ =
        ((Real.rpow (max (∑ i : Fin n, Real.rpow (|x i|) p) 0) (1 / p) : ℝ) : EReal) := by
      simpa using
        (congrArg (fun t => ((Real.rpow t (1 / p) : ℝ) : EReal)) hmax).symm
    _ = phiPow (1 / p) ((∑ i : Fin n, Real.rpow (|x i|) p : ℝ) : EReal) := by
      simp [phiPow, EReal.toReal_coe]

/-- The extended-real coordinate ℓᵖ formula is even. -/
lemma lpNormEReal_neg {n : ℕ} (p : ℝ) (x : Fin n → ℝ) :
    lpNormEReal (n := n) p (-x) = lpNormEReal (n := n) p x := by
  simp [lpNormEReal]

/-- The extended-real coordinate ℓᵖ formula is strictly positive at every nonzero vector. -/
lemma lpNormEReal_pos_of_ne_zero {n : ℕ} {p : ℝ} (x : Fin n → ℝ) (hx : x ≠ 0) :
    (0 : EReal) < lpNormEReal (n := n) p x := by
  classical
  have hx' : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    apply hx
    funext i
    by_contra hxi
    exact h ⟨i, hxi⟩
  rcases hx' with ⟨i, hxi⟩
  have hterm_pos : 0 < Real.rpow (|x i|) p := by
    have habs_pos : 0 < |x i| := abs_pos.mpr hxi
    exact Real.rpow_pos_of_pos habs_pos p
  have hterm_le :
      Real.rpow (|x i|) p ≤ ∑ j : Fin n, Real.rpow (|x j|) p := by
    classical
    have hterm_le' :=
      Finset.single_le_sum (s := (Finset.univ : Finset (Fin n))) (a := i)
        (f := fun j => Real.rpow (|x j|) p)
        (by
          intro j hj
          exact Real.rpow_nonneg (abs_nonneg (x j)) p)
        (by simp)
    simpa using hterm_le'
  have hsum_pos : 0 < ∑ j : Fin n, Real.rpow (|x j|) p := by
    exact lt_of_lt_of_le hterm_pos hterm_le
  have hpow_pos :
      0 < Real.rpow (∑ j : Fin n, Real.rpow (|x j|) p) (1 / p) := by
    exact Real.rpow_pos_of_pos hsum_pos (1 / p)
  have hpow_pos' :
      (0 : EReal) <
        ((Real.rpow (∑ j : Fin n, Real.rpow (|x j|) p) (1 / p) : ℝ) : EReal) := by
    exact_mod_cast hpow_pos
  simpa [lpNormEReal] using hpow_pos'

/-- For `p > 1` and `1 / p + 1 / q = 1`, the coordinate ℓᵖ gauge is closed
and its polar is the coordinate ℓᵠ gauge. -/
lemma lpNormEReal_closedGauge_and_polar {n : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : (1 / p) + (1 / q) = 1) :
    IsClosedGauge (lpNormEReal (n := n) p) ∧
      polarGauge (lpNormEReal (n := n) p) = lpNormEReal (n := n) q := by
  set f : (Fin n → ℝ) → EReal :=
    fun x => (((1 / p : ℝ) * ∑ i : Fin n, Real.rpow (|x i|) p) : EReal) with hf
  have hf_props :
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
          PositivelyHomogeneousOfDegree (n := n) p f := by
    simpa [hf] using (ERealConvex.closedProperConvex_posHomogeneous_coordinatePower (n := n) (p := p) hp)
  have hcor :=
    closedGauge_power_and_polar (n := n) (p := p)
      (q := q) hp hpq (f := f) hf_props.1 hf_props.2.1 hf_props.2.2
  have hcor' :
      let k : (Fin n → ℝ) → EReal := fun x => phiPow (1 / p) (((p : ℝ) : EReal) * f x)
      let kStar : (Fin n → ℝ) → EReal :=
        fun xStar => phiPow (1 / q) (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)
      IsClosedGauge k ∧ polarGauge k = kStar := by
    simpa using hcor
  rcases hcor' with ⟨hk, hpol⟩
  have hp_pos : 0 < p := by linarith
  have h_one_div_lt : (1 / p : ℝ) < 1 := by
    have h :=
      one_div_lt_one_div_of_lt (a := (1 : ℝ)) (b := p) (ha := by norm_num) (h := hp)
    simpa using h
  have hq_inv_pos : 0 < (1 / q : ℝ) := by
    have hq_inv : (1 / q : ℝ) = 1 - 1 / p := by linarith [hpq]
    have hpos : 0 < (1 - 1 / p : ℝ) := by linarith [h_one_div_lt]
    simpa [hq_inv] using hpos
  have hq_pos : 0 < q := one_div_pos.mp hq_inv_pos
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hk_eq :
      (fun x => phiPow (1 / p) (((p : ℝ) : EReal) * f x)) = lpNormEReal (n := n) p := by
    funext x
    set s : ℝ := ∑ i : Fin n, Real.rpow (|x i|) p
    have hmul_real : p * (p⁻¹ * s) = s := by
      field_simp [hp_ne]
    have hmul :
        ((p : ℝ) : EReal) * (((p⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal)) = ((s : ℝ) : EReal) := by
      calc
        ((p : ℝ) : EReal) * (((p⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal)) =
            ((p * (p⁻¹ * s) : ℝ) : EReal) := by
          simp [EReal.coe_mul]
        _ = ((s : ℝ) : EReal) := by
          exact_mod_cast hmul_real
    calc
      phiPow (1 / p) (((p : ℝ) : EReal) * f x) =
          phiPow (1 / p) (((p : ℝ) : EReal) * (((1 / p : ℝ) * s : ℝ) : EReal)) := by
        simp [hf, s, one_div]
      _ = phiPow (1 / p) (((p : ℝ) : EReal) * (((p⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal))) := by
        simp [EReal.coe_mul, one_div]
      _ = phiPow (1 / p) ((s : ℝ) : EReal) := by
        simp [hmul]
      _ = lpNormEReal (n := n) p x := by
        simpa [s] using (lpNormEReal_eq_phiPow_sum (n := n) p x).symm
  have hk_eq' :
      (fun x => phiPow p⁻¹ (((p : ℝ) : EReal) * f x)) = lpNormEReal (n := n) p := by
    simpa [one_div] using hk_eq
  have hfenchel :
      ERealConvex.fenchelConjugate f =
        fun xStar => (((1 / q : ℝ) * ∑ i : Fin n, Real.rpow (|xStar i|) q) : EReal) := by
    simpa [hf] using
      (ERealConvex.fenchelConjugate_coordinatePower (n := n) (p := p) (q := q) hp hpq)
  have hkStar_eq :
      (fun xStar =>
          phiPow (1 / q) (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)) =
        lpNormEReal (n := n) q := by
    funext xStar
    set s : ℝ := ∑ i : Fin n, Real.rpow (|xStar i|) q
    have hmul_real : q * (q⁻¹ * s) = s := by
      field_simp [hq_ne]
    have hmul :
        ((q : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal)) = ((s : ℝ) : EReal) := by
      calc
        ((q : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal)) =
            ((q * (q⁻¹ * s) : ℝ) : EReal) := by
          simp [EReal.coe_mul]
        _ = ((s : ℝ) : EReal) := by
          exact_mod_cast hmul_real
    calc
      phiPow (1 / q) (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar) =
          phiPow (1 / q) (((q : ℝ) : EReal) * (((1 / q : ℝ) * s : ℝ) : EReal)) := by
        simp [hfenchel, s, one_div]
      _ = phiPow (1 / q) (((q : ℝ) : EReal) * (((q⁻¹ : ℝ) : EReal) * ((s : ℝ) : EReal))) := by
        simp [EReal.coe_mul, one_div]
      _ = phiPow (1 / q) ((s : ℝ) : EReal) := by
        simp [hmul]
      _ = lpNormEReal (n := n) q xStar := by
        simpa [s] using (lpNormEReal_eq_phiPow_sum (n := n) q xStar).symm
  have hkStar_eq' :
      (fun xStar =>
          phiPow q⁻¹ (((q : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)) =
        lpNormEReal (n := n) q := by
    simpa [one_div] using hkStar_eq
  refine ⟨?_, ?_⟩
  · simpa [hk_eq'] using hk
  · simpa [hk_eq', hkStar_eq'] using hpol

/-- Whenever the extended-real coordinate ℓᵖ formula is a gauge, it is a norm gauge. -/
lemma isNormGauge_lpNormEReal_of_isGauge {n : ℕ} {p : ℝ}
    (hg : IsGauge (lpNormEReal (n := n) p)) : IsNormGauge (lpNormEReal (n := n) p) := by
  refine ⟨hg, ?_, ?_, ?_⟩
  · intro x
    simp [lpNormEReal]
  · intro x
    simpa using (lpNormEReal_neg (n := n) p x)
  · intro x hx
    exact lpNormEReal_pos_of_ne_zero (n := n) (p := p) x hx

/-- For conjugate exponents with `p > 1`, the coordinate ℓᵖ gauge is closed, the two
coordinate gauges are polar to one another, and both are norm gauges. -/
theorem lpNormEReal_closedNormGauge_duality {n : ℕ} {p q : ℝ} (hp : 1 < p)
    (hpq : (1 / p) + (1 / q) = 1) :
    let k : (Fin n → ℝ) → EReal := lpNormEReal (n := n) p
    let kPolar : (Fin n → ℝ) → EReal := lpNormEReal (n := n) q
    IsClosedGauge k ∧ polarGauge k = kPolar ∧ polarGauge kPolar = k ∧ IsNormGauge k ∧ IsNormGauge kPolar := by
  dsimp
  rcases lpNormEReal_closedGauge_and_polar (n := n) (p := p) (q := q) hp hpq with
    ⟨hk, hpol⟩
  have hpol' :
      polarGauge (lpNormEReal (n := n) q) = lpNormEReal (n := n) p :=
    IsClosedGauge.polar_eq_of_polar_eq (k := lpNormEReal (n := n) p)
      (kPolar := lpNormEReal (n := n) q) hk hpol
  have hnorm_p : IsNormGauge (lpNormEReal (n := n) p) :=
    isNormGauge_lpNormEReal_of_isGauge (n := n) (p := p) hk.1
  have hnorm_q : IsNormGauge (lpNormEReal (n := n) q) := by
    have hqg : IsGauge (lpNormEReal (n := n) q) := by
      simpa [hpol] using (polarGauge_isGauge (k := lpNormEReal (n := n) p))
    exact isNormGauge_lpNormEReal_of_isGauge (n := n) (p := q) hqg
  refine ⟨hk, ?_⟩
  refine ⟨hpol, ?_⟩
  refine ⟨hpol', ?_⟩
  exact ⟨hnorm_p, hnorm_q⟩
