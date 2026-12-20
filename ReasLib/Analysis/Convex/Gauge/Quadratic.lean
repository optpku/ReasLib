/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Quadratic
public import ReasLib.Analysis.Convex.Gauge.Power
import ReasLib.Analysis.Convex.Gauge.PolarSupport
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Gauges from positive definite quadratic forms

For a symmetric positive definite matrix Q, the square root of the
quadratic form of Q is a closed norm gauge. Its polar is the gauge
formed from the inverse matrix, which gives the corresponding
polar-set formulas for quadratic sublevels and planar elliptic disks.

Composing this gauge with a nondecreasing scalar function that is
closed and convex on the nonnegative ray and finite at a positive
argument yields a closed proper convex function under the stated
hypotheses. Its Fenchel conjugate is the monotone conjugate of the
scalar function evaluated at the polar gauge.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped BigOperators Matrix Pointwise

/-- with `Q` symmetric positive definite, the map
`k(x) = ⟪x, Q x⟫^{1/2}` is a closed norm gauge and `kᵒ(x⋆) = ⟪x⋆, Q⁻¹ x⋆⟫^{1/2}`. -/

theorem Matrix.quadraticGauge_and_polar {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let kStar : (Fin n → ℝ) → EReal :=
      fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal)
    IsClosedGauge k ∧ IsNormGauge k ∧ polarGauge k = kStar := by
  classical
  set f : (Fin n → ℝ) → EReal :=
    fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal) with hf
  have hf_closed_proper := Matrix.quadraticHalf_closedConvex_and_proper (Q := Q) hQpos
  have hf_hom := Matrix.quadraticHalf_posHomogeneous (Q := Q)
  have hf_props :
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
          PositivelyHomogeneousOfDegree (n := n) 2 f := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [hf] using hf_closed_proper.1
    · simpa [hf] using hf_closed_proper.2
    · simpa [hf] using hf_hom
  have hcor :=
    closedGauge_power_and_polar (n := n) (p := 2)
      (q := 2) (hp := by norm_num) (hpq := by norm_num) (f := f) hf_props.1 hf_props.2.1
      hf_props.2.2
  have hcor' :
      let k0 : (Fin n → ℝ) → EReal :=
        fun x ↦ phiPow (1 / 2) (((2 : ℝ) : EReal) * f x)
      let kStar0 : (Fin n → ℝ) → EReal :=
        fun xStar ↦ phiPow (1 / 2) (((2 : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)
      IsClosedGauge k0 ∧ polarGauge k0 = kStar0 := by
    simpa using hcor
  rcases hcor' with ⟨hk0, hpol0⟩
  have hnonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ Q.mulVec x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hpos : 0 < x ⬝ᵥ Q.mulVec x := by
        simpa using hQpos.dotProduct_mulVec_pos hx
      exact le_of_lt hpos
  have hnonneg_inv : ∀ xStar : Fin n → ℝ, 0 ≤ xStar ⬝ᵥ (Q⁻¹).mulVec xStar := by
    intro xStar
    have hQinv : Matrix.PosDef (Q⁻¹) := Matrix.PosDef.inv (M := Q) hQpos
    by_cases hx : xStar = 0
    · simp [hx]
    · have hpos : 0 < xStar ⬝ᵥ (Q⁻¹).mulVec xStar := by
        simpa using hQinv.dotProduct_mulVec_pos hx
      exact le_of_lt hpos
  have hk_eq :
      (fun x ↦ phiPow (1 / 2) (((2 : ℝ) : EReal) * f x)) =
        fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal) := by
    funext x
    have hmul : (((2 : ℝ) : EReal) * f x) = ((x ⬝ᵥ Q.mulVec x : ℝ) : EReal) := by
      set q : ℝ := x ⬝ᵥ Q.mulVec x
      simp [hf]
      rw [← EReal.coe_mul]
      have hmul_real : (2 : ℝ) * (2⁻¹ * q) = q := by
        simp
      exact_mod_cast hmul_real
    have hmax : max (x ⬝ᵥ Q.mulVec x) 0 = x ⬝ᵥ Q.mulVec x := by
      exact max_eq_left (hnonneg x)
    simp [hmul, phiPow, hmax, Real.sqrt_eq_rpow]
  have hconj :
      ERealConvex.fenchelConjugate f =
        fun xStar ↦ (((1 / 2 : ℝ) * (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar))) : EReal) := by
    simpa [hf] using (Matrix.fenchelConjugate_quadraticHalf (Q := Q) hQsymm hQpos)
  have hkStar_eq :
      (fun xStar ↦ phiPow (1 / 2) (((2 : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)) =
        fun xStar ↦
          ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) := by
    funext xStar
    have hmul :
        (((2 : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar) =
          ((xStar ⬝ᵥ (Q⁻¹).mulVec xStar : ℝ) : EReal) := by
      set q : ℝ := xStar ⬝ᵥ (Q⁻¹).mulVec xStar
      simp [hconj]
      rw [← EReal.coe_mul]
      have hmul_real : (2 : ℝ) * (2⁻¹ * q) = q := by
        simp
      exact_mod_cast hmul_real
    have hmax : max (xStar ⬝ᵥ (Q⁻¹).mulVec xStar) 0 = xStar ⬝ᵥ (Q⁻¹).mulVec xStar := by
      exact max_eq_left (hnonneg_inv xStar)
    simp [hmul, phiPow, hmax, Real.sqrt_eq_rpow]
  have hk_eq' :
      (fun x ↦ phiPow 2⁻¹ (((2 : ℝ) : EReal) * f x)) =
        fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal) := by
    simpa [one_div] using hk_eq
  have hkStar_eq' :
      (fun xStar ↦ phiPow 2⁻¹ (((2 : ℝ) : EReal) * ERealConvex.fenchelConjugate f xStar)) =
        fun xStar ↦
          ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) := by
    simpa [one_div] using hkStar_eq
  have hk : IsClosedGauge (fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) := by
    simpa [hk_eq'] using hk0
  have hpol :
      polarGauge (fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) =
        fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) := by
    simpa [hk_eq', hkStar_eq'] using hpol0
  have hnorm :
      IsNormGauge (fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) := by
    refine ⟨hk.1, ?_, ?_, ?_⟩
    · intro x
      simp
    · intro x
      have : (-x) ⬝ᵥ Q.mulVec (-x) = x ⬝ᵥ Q.mulVec x := by
        simp [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
      simp [this]
    · intro x hx
      have hpos : 0 < x ⬝ᵥ Q.mulVec x := by
        simpa using hQpos.dotProduct_mulVec_pos hx
      have hpos' : 0 < Real.sqrt (x ⬝ᵥ Q.mulVec x) := (Real.sqrt_pos.mpr hpos)
      exact (EReal.coe_lt_coe_iff.2 hpos')
  refine ⟨hk, hnorm, hpol⟩

/-- The quadratic sublevel set agrees with the unit sublevel of its square-root gauge. -/

private lemma quadraticSublevel_eq_sqrtSublevel {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    {x | x ⬝ᵥ (Q.mulVec x) ≤ (1 : ℝ)} =
      {x | ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal) ≤ (1 : EReal)} := by
  ext x
  constructor
  · intro hx
    exact (EReal.coe_le_coe_iff).2 ((Real.sqrt_le_one).2 hx)
  · intro hx
    exact (Real.sqrt_le_one).1 ((EReal.coe_le_coe_iff).1 hx)

/-- The inverse quadratic sublevel set agrees with the unit sublevel of its square-root gauge. -/

private lemma invSqrtSublevel_eq_quadraticSublevel {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    {xStar | ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) ≤ (1 : EReal)} =
      {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} :=
  (quadraticSublevel_eq_sqrtSublevel Q⁻¹).symm

/-- Let `Q` be a symmetric positive definite `n × n` matrix. Define the convex set
`C = {x | ⟪x, Q x⟫ ≤ 1}`. Then its polar (with respect to the pairing `⟪x, x⋆⟫`) is
`C^∘ = {x⋆ | ⟪x⋆, Q⁻¹ x⋆⟫ ≤ 1}`. -/

theorem Matrix.polar_quadraticSublevel {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm)
    (hQpos : Matrix.PosDef Q) :
    let C : Set (Fin n → ℝ) := {x | x ⬝ᵥ (Q.mulVec x) ≤ (1 : ℝ)}
    {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} = {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} := by
  classical
  intro C
  set k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal) with hk_def
  set kStar : (Fin n → ℝ) → EReal :=
    fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) with hkStar_def
  have hk_all :
      IsClosedGauge k ∧ IsNormGauge k ∧ polarGauge k = kStar := by
    simpa [hk_def, hkStar_def] using
      (Matrix.quadraticGauge_and_polar (Q := Q) hQsymm hQpos)
  rcases hk_all with ⟨-, hk_norm, hpol⟩
  have hk_gauge : IsGauge k := hk_norm.1
  have hC : C = {x | k x ≤ (1 : EReal)} := by
    simpa [C, hk_def] using (quadraticSublevel_eq_sqrtSublevel (Q := Q))
  have hpolar :
      {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} =
        {xStar | polarGauge k xStar ≤ (1 : EReal)} := by
    simpa [hC] using (unitSublevel_polarGauge_eq_polarSet (k := k) hk_gauge).symm
  have hpol' :
      {xStar | polarGauge k xStar ≤ (1 : EReal)} = {xStar | kStar xStar ≤ (1 : EReal)} := by
    ext xStar
    simp [hpol]
  calc
    {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} =
        {xStar | polarGauge k xStar ≤ (1 : EReal)} := hpolar
    _ = {xStar | kStar xStar ≤ (1 : EReal)} := hpol'
    _ = {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} := by
      simpa [hkStar_def] using (invSqrtSublevel_eq_quadraticSublevel (Q := Q))

/-- `Ring.inverse` on a unit-valued function agrees with pointwise inversion. -/

private lemma ring_inverse_apply_of_isUnit {ι : Type*} (v : ι → ℝ) (hv : IsUnit v) (i : ι) :
    Ring.inverse v i = (v i)⁻¹ := by
  have hi : IsUnit (v i) := Pi.isUnit_iff.mp hv i
  have hmul : v i * Ring.inverse v i = 1 :=
    congrFun (Ring.mul_inverse_cancel v hv) i
  exact (hi.mul_eq_one_iff_inv_eq.mp hmul).symm

/-- Quadratic form of a diagonal matrix on `Fin 2`. -/

private lemma quadraticForm_diagonal_fin2 (v : Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((Matrix.diagonal v).mulVec x) = v 0 * (x 0)^2 + v 1 * (x 1)^2 := by
  classical
  simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, pow_two, mul_left_comm]

/-- The diagonal matrix for the elliptic disk is positive definite. -/

private lemma posDef_diagonal_inv_sq_fin2 {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    Matrix.PosDef (Matrix.diagonal ![(α₁ ^ 2)⁻¹, (α₂ ^ 2)⁻¹]) := by
  classical
  refine (Matrix.posDef_diagonal_iff).2 ?_
  intro i
  fin_cases i
  · have h : 0 < α₁ ^ 2 := sq_pos_of_ne_zero hα₁
    simpa using (inv_pos.mpr h)
  · have h : 0 < α₂ ^ 2 := sq_pos_of_ne_zero hα₂
    simpa using (inv_pos.mpr h)

/-- Quadratic form for the inverse diagonal matrix in the elliptic disk. -/

private lemma quadraticForm_inv_diagonal_inv_sq_fin2 {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0)
    (hα₂ : α₂ ≠ 0) (x : Fin 2 → ℝ) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(α₁ ^ 2)⁻¹, (α₂ ^ 2)⁻¹]
    x ⬝ᵥ ((Q⁻¹).mulVec x) = α₁ ^ 2 * (x 0)^2 + α₂ ^ 2 * (x 1)^2 := by
  classical
  intro Q
  let v : Fin 2 → ℝ := ![(α₁ ^ 2)⁻¹, (α₂ ^ 2)⁻¹]
  have hunit : IsUnit v := by
    refine (Pi.isUnit_iff).2 ?_
    intro i
    fin_cases i
    · exact (isUnit_iff_ne_zero).2 (inv_ne_zero (pow_ne_zero 2 hα₁))
    · exact (isUnit_iff_ne_zero).2 (inv_ne_zero (pow_ne_zero 2 hα₂))
  have hdiag : Q⁻¹ = Matrix.diagonal (Ring.inverse v) := by
    simp [Q, v, Matrix.inv_diagonal]
  have hform :
      x ⬝ᵥ ((Matrix.diagonal (Ring.inverse v)).mulVec x) =
        Ring.inverse v 0 * (x 0)^2 + Ring.inverse v 1 * (x 1)^2 := by
    simpa using
      (quadraticForm_diagonal_fin2 (v := Ring.inverse v) (x := x))
  calc
    x ⬝ᵥ ((Q⁻¹).mulVec x) =
        Ring.inverse v 0 * (x 0)^2 + Ring.inverse v 1 * (x 1)^2 := by
          simpa [hdiag] using hform
    _ = α₁ ^ 2 * (x 0)^2 + α₂ ^ 2 * (x 1)^2 := by
      simp [v, ring_inverse_apply_of_isUnit, hunit, inv_inv]

/-- Let `C ⊆ ℝ²` be the elliptic disk

`C = {(ξ₁, ξ₂) | (ξ₁^2 / α₁^2) + (ξ₂^2 / α₂^2) ≤ 1}`.

Then its polar set is the elliptic disk

`C^∘ = {(ξ₁⋆, ξ₂⋆) | α₁^2 * (ξ₁⋆)^2 + α₂^2 * (ξ₂⋆)^2 ≤ 1}`. -/

theorem polar_ellipticDisk {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    let C : Set (Fin 2 → ℝ) :=
      {x | (x 0) ^ 2 / α₁ ^ 2 + (x 1) ^ 2 / α₂ ^ 2 ≤ (1 : ℝ)}
    {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} =
      {xStar | α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 ≤ (1 : ℝ)} := by
  classical
  intro C
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(α₁ ^ 2)⁻¹, (α₂ ^ 2)⁻¹]
  have hQsymm : Q.IsSymm := by
    simp [Q]
  have hQpos : Matrix.PosDef Q := by
    simpa [Q] using (posDef_diagonal_inv_sq_fin2 (α₁ := α₁) (α₂ := α₂) hα₁ hα₂)
  have hC : {x | x ⬝ᵥ (Q.mulVec x) ≤ (1 : ℝ)} = C := by
    ext x
    simp [C, Q, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, pow_two,
      div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have hpolar :
      {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} =
        {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} := by
    rw [← hC]
    exact (Matrix.polar_quadraticSublevel (Q := Q) hQsymm hQpos)
  have hQinv :
      {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} =
        {xStar | α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 ≤ (1 : ℝ)} := by
    ext xStar
    have hq :
        xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) =
          α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 := by
      simpa [Q] using
        (quadraticForm_inv_diagonal_inv_sq_fin2 (α₁ := α₁) (α₂ := α₂)
          hα₁ hα₂ (x := xStar))
    constructor
    · intro hx
      change α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 ≤ (1 : ℝ)
      have hx' : xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ) := hx
      calc
        α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 =
            xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) := by
              symm
              exact hq
        _ ≤ (1 : ℝ) := hx'
    · intro hx
      change xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)
      have hx' : α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 ≤ (1 : ℝ) := hx
      calc
        xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) =
            α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 := hq
        _ ≤ (1 : ℝ) := hx'
  calc
    {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} =
        {xStar | xStar ⬝ᵥ ((Q⁻¹).mulVec xStar) ≤ (1 : ℝ)} := hpolar
    _ =
        {xStar | α₁ ^ 2 * (xStar 0) ^ 2 + α₂ ^ 2 * (xStar 1) ^ 2 ≤ (1 : ℝ)} := hQinv

/-- A monotone convex profile with closed epigraph on the nonnegative ray and a finite
value at a positive real gives a convex function of the quadratic norm gauge. -/
private lemma quadraticGauge_comp_convex {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q)
    (g : EReal → EReal)
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g)
    (hg_convex :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
    ConvexFunction f := by
  let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ Q.mulVec x) : ℝ) : EReal)
  have hk : IsNormGauge k := (Matrix.quadraticGauge_and_polar Q hQsymm hQpos).2.1
  exact hk.1.convexFunction_comp_profile hk.2.1 hgζ hg_mono hg_convex hg_closed

/-- A profile with closed epigraph on the nonnegative ray gives a lower semicontinuous
function of the square root of the quadratic form. -/
private lemma quadraticGauge_comp_lowerSemicontinuous {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (_hQsymm : Q.IsSymm) (_hQpos : Matrix.PosDef Q)
    (g : EReal → EReal)
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
    LowerSemicontinuous f := by
  exact lowerSemicontinuous_comp_nonneg_profile
    (r := fun x : Fin n → ℝ ↦ Real.sqrt (x ⬝ᵥ Q.mulVec x))
    ((continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).sqrt)
    (fun _ ↦ Real.sqrt_nonneg _) hg_closed

/-- A monotone convex profile with closed epigraph on the nonnegative ray and a finite
value at a positive real gives a proper convex function of the quadratic norm gauge. -/
private lemma quadraticGauge_comp_proper {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q)
    (g : EReal → EReal)
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g)
    (hg_convex :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
  let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ Q.mulVec x) : ℝ) : EReal)
  have hk : IsNormGauge k := (Matrix.quadraticGauge_and_polar Q hQsymm hQpos).2.1
  exact hk.1.properConvexFunctionOn_comp_profile hk.2.1 hgζ hg_mono hg_convex hg_closed

/-- Conjugate of `g ∘ k` for the quadratic norm gauge. -/

private lemma quadraticGauge_comp_fenchelConjugate {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q)
    (g : EReal → EReal)
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g) (hg_top : g ⊤ = ⊤) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
    let kStar : (Fin n → ℝ) → EReal :=
      fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal)
    ERealConvex.fenchelConjugate f = fun xStar ↦ monotoneConjugateERealNonneg g (kStar xStar) := by
  classical
  set k : (Fin n → ℝ) → EReal :=
    fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal) with hk_def
  set f : (Fin n → ℝ) → EReal := fun x ↦ g (k x) with hf_def
  set kStar : (Fin n → ℝ) → EReal :=
    fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) with hkStar_def
  have hk_all :
      IsClosedGauge k ∧ IsNormGauge k ∧ polarGauge k = kStar := by
    simpa [hk_def, hkStar_def] using
      (Matrix.quadraticGauge_and_polar (Q := Q) hQsymm hQpos)
  rcases hk_all with ⟨hk_closed, -, hpol⟩
  funext xStar
  simpa only [hpol] using
    ERealConvex.fenchelConjugate_closedGauge_comp hk_closed hf_def hg_mono hg_top hgζ xStar

/-- For a symmetric positive definite matrix `Q`, let `k(x) = ⟪x, Q x⟫^{1/2}`. A
monotone profile `g` that is convex with closed epigraph on the nonnegative ray,
is finite at a positive real, and sends `⊤` to `⊤` gives a closed proper convex
composition `g ∘ k`. Its Fenchel conjugate is the monotone conjugate of `g`
evaluated at the square-root gauge of the inverse matrix. -/
theorem Matrix.quadraticGauge_comp_closedProperConvex_and_conjugate {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q)
    (g : EReal → EReal)
    (hgζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hg_mono : Monotone g)
    (hg_convex :
      ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal)))
    (hg_closed :
      IsClosed (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t ↦ g (t 0 : EReal))))
    (hg_top : g ⊤ = ⊤) :
    let k : (Fin n → ℝ) → EReal := fun x ↦ ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)
    let f : (Fin n → ℝ) → EReal := fun x ↦ g (k x)
    let kStar : (Fin n → ℝ) → EReal :=
      fun xStar ↦ ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal)
    ERealFunction.ClosedConvexFunction f ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        ERealConvex.fenchelConjugate f =
          fun xStar ↦ monotoneConjugateERealNonneg g (kStar xStar) := by
  have hconv :
      ConvexFunction (fun x : Fin n → ℝ ↦
        g ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) :=
    quadraticGauge_comp_convex (Q := Q) hQsymm hQpos (g := g) hgζ hg_mono hg_convex
      hg_closed
  have hls :
      LowerSemicontinuous (fun x : Fin n → ℝ ↦
        g ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) :=
    quadraticGauge_comp_lowerSemicontinuous (Q := Q) hQsymm hQpos (g := g) hg_closed
  have hproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x : Fin n → ℝ ↦ g ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) :=
    quadraticGauge_comp_proper (Q := Q) hQsymm hQpos (g := g) hgζ hg_mono hg_convex
      hg_closed
  have hconj :
      ERealConvex.fenchelConjugate (fun x : Fin n → ℝ ↦
        g ((Real.sqrt (x ⬝ᵥ (Q.mulVec x)) : ℝ) : EReal)) =
        fun xStar ↦
          monotoneConjugateERealNonneg g
            ((Real.sqrt (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar)) : ℝ) : EReal) :=
    quadraticGauge_comp_fenchelConjugate (Q := Q) hQsymm hQpos (g := g) hgζ hg_mono hg_top
  refine ⟨?_, hproper, ?_⟩
  · exact ⟨hconv, hls⟩
  · simpa using hconj
