/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Distribution.BoundedVariation
public import ReasLib.Analysis.Distribution.TotalVariation.Algebra

/-!
# The normed space of functions of bounded variation

The space `BV(Ω)` inherits its real vector-space operations from
`L¹(Ω)`. Subadditivity and absolute homogeneity of total variation give
the normed-space axioms for the sum of the `L¹) norm and total variation.
Each summand is bounded by the BV norm. The underlying `L¹` projection
is injective and continuous linear with operator norm at most one.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

namespace BV

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- Two elements of `BV(Ω)` are equal once their underlying `L¹(Ω)` realizations agree. -/
@[ext]
theorem ext {u v : BV(Ω)} (h : u.toL1 = v.toL1) : u = v := by
  -- Equality of the stored `L¹(Ω)` data determines equality in the defining subtype.
  exact Subtype.ext h

/-- The underlying `L¹(Ω)` projection on `BV(Ω)` is injective. -/
theorem toL1_injective : Function.Injective (fun u : BV(Ω) ↦ u.toL1) := by
  -- The subtype is determined by its first projection.
  intro u v h
  exact ext h

/-- The zero `L¹(Ω)` function is BV-admissible. -/
theorem isBV_zero : IsBV (0 : MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) := by
  -- Both the `L¹` norm and the raw total variation vanish at the zero function.
  simp [IsBV, totalVariation_zero]

/-- The sum of two bounded-variation functions is BV-admissible. -/
theorem isBV_add (u v : BV(Ω)) : IsBV (u.toL1 + v.toL1) := by
  -- Bound the BV quantity of the sum by the sum of the two already-finite BV quantities.
  have hu : (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) < ⊤ := by
    simpa [IsBV] using isBV_toL1 u
  have hv : (((‖v.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation v.toL1) < ⊤ := by
    simpa [IsBV] using isBV_toL1 v
  rw [IsBV]
  have hnorm :
      ((‖u.toL1 + v.toL1‖ : ℝ) : EReal) ≤
        ((‖u.toL1‖ : ℝ) : EReal) + ((‖v.toL1‖ : ℝ) : EReal) := by
    exact_mod_cast norm_add_le u.toL1 v.toL1
  have hsum :
      ((‖u.toL1 + v.toL1‖ : ℝ) : EReal) +
          VariationalRegularization.totalVariation (u.toL1 + v.toL1) ≤
        (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) +
          (((‖v.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation v.toL1) := by
    calc
      ((‖u.toL1 + v.toL1‖ : ℝ) : EReal) +
          VariationalRegularization.totalVariation (u.toL1 + v.toL1)
          ≤ (((‖u.toL1‖ : ℝ) : EReal) + ((‖v.toL1‖ : ℝ) : EReal)) +
              (VariationalRegularization.totalVariation u.toL1 +
                VariationalRegularization.totalVariation v.toL1) := by
                  exact add_le_add hnorm (totalVariation_add_le u.toL1 v.toL1)
      _ = (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) +
            (((‖v.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation v.toL1) := by
            ac_rfl
  exact lt_of_le_of_lt hsum (by simpa [add_assoc] using EReal.add_lt_top hu.ne hv.ne)

/-- The negation of a bounded-variation function is BV-admissible. -/
theorem isBV_neg (u : BV(Ω)) : IsBV (-u.toL1) := by
  -- The BV quantity is unchanged by negation.
  simpa [IsBV, totalVariation_neg] using isBV_toL1 u

/-- The difference of two bounded-variation functions is BV-admissible. -/
theorem isBV_sub (u v : BV(Ω)) : IsBV (u.toL1 - v.toL1) := by
  -- Repackage the negative summand as a `BV(Ω)` element and reuse additive closure.
  let w : BV(Ω) := ofLp (-v.toL1) (isBV_neg v)
  have hw : IsBV (u.toL1 + w.toL1) := isBV_add u w
  change IsBV (u.toL1 + -v.toL1) at hw
  simpa [sub_eq_add_neg] using hw

/-- Natural-number multiples of bounded-variation functions stay BV-admissible. -/
theorem isBV_nsmul (n : ℕ) (u : BV(Ω)) : IsBV (n • u.toL1) := by
  induction n with
  | zero =>
      simpa using isBV_zero (Ω := Ω)
  | succ n ih =>
      let v : BV(Ω) := ofLp (n • u.toL1) ih
      have hv : IsBV (u.toL1 + v.toL1) := isBV_add u v
      change IsBV (u.toL1 + n • u.toL1) at hv
      simpa [succ_nsmul, add_comm] using hv

/-- Integer multiples of bounded-variation functions stay BV-admissible. -/
theorem isBV_zsmul (z : ℤ) (u : BV(Ω)) : IsBV (z • u.toL1) := by
  cases z with
  | ofNat n =>
      simpa using isBV_nsmul n u
  | negSucc n =>
      let v : BV(Ω) := ofLp ((n + 1) • u.toL1) (isBV_nsmul (n + 1) u)
      have hv : IsBV (-v.toL1) := isBV_neg v
      change IsBV (-((n + 1) • u.toL1)) at hv
      simpa using hv

/-- Real scalar multiples of bounded-variation functions stay BV-admissible. -/
theorem isBV_smul (a : ℝ) (u : BV(Ω)) : IsBV (a • u.toL1) := by
  -- The raw total variation scales at most by `‖a‖`, so finiteness is preserved.
  rw [IsBV]
  have hu : (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) < ⊤ := by
    simpa [IsBV] using isBV_toL1 u
  have htv_top : VariationalRegularization.totalVariation u.toL1 ≠ ⊤ := by
    intro htop
    exact (show (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) = ⊤ by
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot ‖u.toL1‖)]).not_lt hu
  have hbound :
      ((‖a • u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation (a • u.toL1) ≤
        (((‖a‖ * ‖u.toL1‖ : ℝ) : EReal) +
          (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation u.toL1)) := by
    have hnorm :
        ((‖a • u.toL1‖ : ℝ) : EReal) =
          (((‖a‖ * ‖u.toL1‖ : ℝ)) : EReal) := by
      exact_mod_cast (by simpa [Real.norm_eq_abs] using (norm_smul a u.toL1))
    exact add_le_add (le_of_eq hnorm) (totalVariation_smul_le a u.toL1)
  have hfinite :
      (((‖a‖ * ‖u.toL1‖ : ℝ) : EReal) +
          (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation u.toL1)) < ⊤ := by
    have hmul_top :
        (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation u.toL1) ≠ ⊤ := by
      exact (EReal.mul_ne_top ((‖a‖ : ℝ) : EReal) (VariationalRegularization.totalVariation u.toL1)).2
        ⟨Or.inl (EReal.coe_ne_bot ‖a‖), Or.inl (by exact_mod_cast norm_nonneg a),
          Or.inl (EReal.coe_ne_top ‖a‖), Or.inr htv_top⟩
    exact EReal.add_lt_top (EReal.coe_ne_top (‖a‖ * ‖u.toL1‖)) hmul_top
  exact lt_of_le_of_lt hbound hfinite

end BV

/-- The zero element of `BV(Ω)` induced from the canonical `L¹(Ω)` zero. -/
instance instZeroBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : Zero (BV(Ω)) :=
  ⟨BV.ofLp 0 BV.isBV_zero⟩

/-- Addition on `BV(Ω)` induced from the canonical `L¹(Ω)` addition. -/
instance instAddBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : Add (BV(Ω)) :=
  ⟨fun u v ↦ BV.ofLp (u.toL1 + v.toL1) (BV.isBV_add u v)⟩

/-- Negation on `BV(Ω)` induced from the canonical `L¹(Ω)` negation. -/
instance instNegBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : Neg (BV(Ω)) :=
  ⟨fun u ↦ BV.ofLp (-u.toL1) (BV.isBV_neg u)⟩

/-- Subtraction on `BV(Ω)` induced from the canonical `L¹(Ω)` subtraction. -/
instance instSubBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : Sub (BV(Ω)) :=
  ⟨fun u v ↦ BV.ofLp (u.toL1 - v.toL1) (BV.isBV_sub u v)⟩

/-- Natural scalar multiplication on `BV(Ω)` induced from `L¹(Ω)`. -/
instance instNSMulBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : SMul ℕ (BV(Ω)) :=
  ⟨fun n u ↦ BV.ofLp (n • u.toL1) (BV.isBV_nsmul n u)⟩

/-- Integer scalar multiplication on `BV(Ω)` induced from `L¹(Ω)`. -/
instance instZSMulBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : SMul ℤ (BV(Ω)) :=
  ⟨fun z u ↦ BV.ofLp (z • u.toL1) (BV.isBV_zsmul z u)⟩

/-- Real scalar multiplication on `BV(Ω)` induced from `L¹(Ω)`. -/
instance instSMulRealBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} : SMul ℝ (BV(Ω)) :=
  ⟨fun a u ↦ BV.ofLp (a • u.toL1) (BV.isBV_smul a u)⟩

namespace BV

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- The raw total variation of a bounded-variation element is finite
above. -/
theorem lpTotalVariation_ne_top (u : BV(Ω)) :
    VariationalRegularization.totalVariation u.toL1 ≠ ⊤ := by
  -- A finite BV quantity cannot contain a `⊤` total-variation summand.
  intro htop
  have hlt := norm_add_totalVariation_lt_top u
  exact (show (((‖u.toL1‖ : ℝ) : EReal) + VariationalRegularization.totalVariation u.toL1) = ⊤ by
    rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot ‖u.toL1‖)]).not_lt hlt

/-- The raw total variation of a bounded-variation element is never
`⊥`. -/
theorem lpTotalVariation_ne_bot (u : BV(Ω)) :
    VariationalRegularization.totalVariation u.toL1 ≠ ⊥ := by
  -- Nonnegativity rules out the lower infinite value.
  exact ne_of_gt <| lt_of_lt_of_le (by simp) (totalVariation_nonneg u.toL1)

/-- The BV norm splits into the `L¹(Ω)` norm plus the real-valued raw
total variation. -/
theorem norm_eq_normToL1_add_lpTotalVariation (u : BV(Ω)) :
    ‖u‖ =
      ‖u.toL1‖ + (VariationalRegularization.totalVariation u.toL1).toReal := by
  -- Convert the defining `EReal.toReal` formula to an ordinary real sum using finiteness.
  rw [norm_def, EReal.toReal_add (EReal.coe_ne_top ‖u.toL1‖) (EReal.coe_ne_bot ‖u.toL1‖)
    (lpTotalVariation_ne_top u) (lpTotalVariation_ne_bot u)]
  simp

/-- The `L¹(Ω)` projection of the zero element of `BV(Ω)` is zero. -/
@[simp]
theorem toL1_zero : (0 : BV(Ω)).toL1 = 0 := rfl

/-- The `L¹(Ω)` projection of a sum in `BV(Ω)` is the sum of the projections. -/
@[simp]
theorem toL1_add (u v : BV(Ω)) : (u + v).toL1 = u.toL1 + v.toL1 := rfl

/-- The `L¹(Ω)` projection of a negation in `BV(Ω)` is the negation of the projection. -/
@[simp]
theorem toL1_neg (u : BV(Ω)) : (-u).toL1 = -u.toL1 := rfl

/-- The `L¹(Ω)` projection of a difference in `BV(Ω)` is the difference of the projections. -/
@[simp]
theorem toL1_sub (u v : BV(Ω)) : (u - v).toL1 = u.toL1 - v.toL1 := rfl

/-- The `L¹(Ω)` projection of a natural multiple in `BV(Ω)` is the corresponding multiple in
`L¹(Ω)`. -/
@[simp]
theorem toL1_nsmul (n : ℕ) (u : BV(Ω)) : (n • u).toL1 = n • u.toL1 := rfl

/-- The `L¹(Ω)` projection of an integer multiple in `BV(Ω)` is the corresponding multiple in
`L¹(Ω)`. -/
@[simp]
theorem toL1_zsmul (z : ℤ) (u : BV(Ω)) : (z • u).toL1 = z • u.toL1 := rfl

/-- The `L¹(Ω)` projection of a real scalar multiple in `BV(Ω)` is the corresponding scalar
multiple in `L¹(Ω)`. -/
@[simp]
theorem toL1_smul (a : ℝ) (u : BV(Ω)) : (a • u).toL1 = a • u.toL1 := rfl

/-- The real-valued raw total variation is subadditive on `BV(Ω)`. -/
theorem totalVariation_toReal_add_le (u v : BV(Ω)) :
    (VariationalRegularization.totalVariation (u + v).toL1).toReal ≤
      (VariationalRegularization.totalVariation u.toL1).toReal +
        (VariationalRegularization.totalVariation v.toL1).toReal := by
  -- Transport the raw `EReal` inequality to reals using finiteness on BV elements.
  have hraw := totalVariation_add_le u.toL1 v.toL1
  have htop :
      VariationalRegularization.totalVariation u.toL1 +
          VariationalRegularization.totalVariation v.toL1 ≠ ⊤ := by
    exact EReal.add_ne_top (lpTotalVariation_ne_top u) (lpTotalVariation_ne_top v)
  have hreal :
      (VariationalRegularization.totalVariation (u + v).toL1).toReal ≤
        (VariationalRegularization.totalVariation u.toL1 +
          VariationalRegularization.totalVariation v.toL1).toReal :=
    EReal.toReal_le_toReal hraw (lpTotalVariation_ne_bot (u + v)) htop
  calc
    (VariationalRegularization.totalVariation (u + v).toL1).toReal
        ≤ (VariationalRegularization.totalVariation u.toL1 +
            VariationalRegularization.totalVariation v.toL1).toReal := hreal
    _ = (VariationalRegularization.totalVariation u.toL1).toReal +
          (VariationalRegularization.totalVariation v.toL1).toReal := by
            rw [EReal.toReal_add (lpTotalVariation_ne_top u) (lpTotalVariation_ne_bot u)
              (lpTotalVariation_ne_top v) (lpTotalVariation_ne_bot v)]

/-- Real scaling commutes with the real-valued raw total variation on
`BV(Ω)`. -/
theorem totalVariation_toReal_smul (a : ℝ) (u : BV(Ω)) :
    (VariationalRegularization.totalVariation (a • u.toL1)).toReal =
      ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal := by
  by_cases ha_zero : a = 0
  · -- The zero scalar collapses both sides to zero.
    subst ha_zero
    simp [totalVariation_zero]
  have ha_norm_nonneg : 0 ≤ ‖a‖ := norm_nonneg a
  have hmul_top :
      (((‖a‖ : ℝ) : EReal) * VariationalRegularization.totalVariation u.toL1) ≠ ⊤ := by
    exact (EReal.mul_ne_top ((‖a‖ : ℝ) : EReal) (VariationalRegularization.totalVariation u.toL1)).2
      ⟨Or.inl (EReal.coe_ne_bot ‖a‖), Or.inl (by exact_mod_cast ha_norm_nonneg),
        Or.inl (EReal.coe_ne_top ‖a‖), Or.inr (lpTotalVariation_ne_top u)⟩
  have hle_raw := totalVariation_smul_le a u.toL1
  have hle :
      (VariationalRegularization.totalVariation (a • u.toL1)).toReal ≤
        ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal := by
    have htoReal :
        (VariationalRegularization.totalVariation (a • u.toL1)).toReal ≤
          ((((‖a‖ : ℝ) : EReal) *
            VariationalRegularization.totalVariation u.toL1)).toReal :=
      EReal.toReal_le_toReal hle_raw (lpTotalVariation_ne_bot (a • u)) hmul_top
    simpa [EReal.toReal_mul] using htoReal
  have hrev_raw := totalVariation_smul_le a⁻¹ (a • u).toL1
  have hrev :
      (VariationalRegularization.totalVariation u.toL1).toReal ≤
        ‖a⁻¹‖ * (VariationalRegularization.totalVariation (a • u.toL1)).toReal := by
    have hmul_top_rev :
        (((‖a⁻¹‖ : ℝ) : EReal) *
            VariationalRegularization.totalVariation (a • u.toL1)) ≠ ⊤ := by
      exact (EReal.mul_ne_top ((‖a⁻¹‖ : ℝ) : EReal)
        (VariationalRegularization.totalVariation (a • u.toL1))).2
        ⟨Or.inl (EReal.coe_ne_bot ‖a⁻¹‖), Or.inl (by exact_mod_cast norm_nonneg a⁻¹),
          Or.inl (EReal.coe_ne_top ‖a⁻¹‖), Or.inr (lpTotalVariation_ne_top (a • u))⟩
    have hbot :
        VariationalRegularization.totalVariation (a⁻¹ • (a • u).toL1) ≠ ⊥ := by
      simpa [toL1_smul, smul_smul, inv_mul_cancel₀ ha_zero] using lpTotalVariation_ne_bot u
    have htoReal :
        (VariationalRegularization.totalVariation (a⁻¹ • (a • u).toL1)).toReal ≤
          ((((‖a⁻¹‖ : ℝ) : EReal) *
            VariationalRegularization.totalVariation (a • u.toL1))).toReal :=
      EReal.toReal_le_toReal hrev_raw hbot hmul_top_rev
    simpa [toL1_smul, smul_smul, inv_mul_cancel₀ ha_zero, EReal.toReal_mul] using htoReal
  have hnorm_mul_inv : ‖a‖ * ‖a⁻¹‖ = 1 := by
    calc
      ‖a‖ * ‖a⁻¹‖ = ‖a * a⁻¹‖ := by rw [norm_mul]
      _ = 1 := by simp [ha_zero]
  have hge :
      ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal ≤
        (VariationalRegularization.totalVariation (a • u.toL1)).toReal := by
    calc
      ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal
          ≤ ‖a‖ * (‖a⁻¹‖ *
              (VariationalRegularization.totalVariation (a • u.toL1)).toReal) := by
                exact mul_le_mul_of_nonneg_left hrev ha_norm_nonneg
      _ = (VariationalRegularization.totalVariation (a • u.toL1)).toReal := by
            rw [← mul_assoc, hnorm_mul_inv, one_mul]
  exact le_antisymm hle hge

/-- The `L¹(Ω)` norm is controlled by the BV norm. -/
theorem normToL1_le (u : BV(Ω)) : ‖u.toL1‖ ≤ ‖u‖ := by
  -- The BV norm is the sum of the `L¹` norm and a nonnegative variation term.
  rw [norm_eq_normToL1_add_lpTotalVariation]
  have htv_nonneg : 0 ≤ (VariationalRegularization.totalVariation u.toL1).toReal := by
    exact EReal.toReal_nonneg (totalVariation_nonneg u.toL1)
  linarith

/-- The real-valued raw total variation is controlled by the BV norm. -/
theorem lpTotalVariationToReal_le_norm (u : BV(Ω)) :
    (VariationalRegularization.totalVariation u.toL1).toReal ≤ ‖u‖ := by
  -- The same norm decomposition controls the variation summand.
  rw [norm_eq_normToL1_add_lpTotalVariation]
  have hnorm_nonneg : 0 ≤ ‖u.toL1‖ := norm_nonneg _
  linarith [hnorm_nonneg]

/-- The raw `EReal` total variation is controlled by the BV norm. -/
theorem lpTotalVariation_le_coe_norm (u : BV(Ω)) :
    VariationalRegularization.totalVariation u.toL1 ≤ (‖u‖ : EReal) := by
  -- First compare `TV` with its finite real value, then compare that value with the BV norm.
  have hreal : (((VariationalRegularization.totalVariation u.toL1).toReal : ℝ) : EReal) ≤ (‖u‖ : EReal) := by
    exact_mod_cast lpTotalVariationToReal_le_norm u
  exact (EReal.le_coe_toReal (lpTotalVariation_ne_top u)).trans hreal

/-- The BV norm vanishes at zero. -/
theorem norm_zero : ‖(0 : BV(Ω))‖ = 0 := by
  -- Both summands in the norm decomposition vanish at zero.
  rw [norm_eq_normToL1_add_lpTotalVariation]
  simp [totalVariation_zero]

/-- The BV norm is invariant under negation. -/
theorem norm_neg (u : BV(Ω)) : ‖-u‖ = ‖u‖ := by
  -- Negation preserves both the `L¹` norm and the raw total variation.
  rw [norm_eq_normToL1_add_lpTotalVariation, norm_eq_normToL1_add_lpTotalVariation]
  simp [totalVariation_neg]

/-- The BV norm is subadditive. -/
theorem norm_add_le (u v : BV(Ω)) : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  -- Control the two BV norm summands separately, then regroup the result.
  calc
    ‖u + v‖
        = ‖(u + v).toL1‖ +
            (VariationalRegularization.totalVariation (u + v).toL1).toReal :=
          norm_eq_normToL1_add_lpTotalVariation (u + v)
    _ ≤ (‖u.toL1‖ + ‖v.toL1‖) +
          ((VariationalRegularization.totalVariation u.toL1).toReal +
            (VariationalRegularization.totalVariation v.toL1).toReal) := by
            gcongr
            · exact _root_.norm_add_le u.toL1 v.toL1
            · exact totalVariation_toReal_add_le u v
    _ = (‖u.toL1‖ + (VariationalRegularization.totalVariation u.toL1).toReal) +
          (‖v.toL1‖ + (VariationalRegularization.totalVariation v.toL1).toReal) := by ring
    _ = ‖u‖ + ‖v‖ := by
          rw [norm_eq_normToL1_add_lpTotalVariation, norm_eq_normToL1_add_lpTotalVariation]

/-- The BV norm separates points. -/
theorem norm_eq_zero_iff (u : BV(Ω)) : ‖u‖ = 0 ↔ u = 0 := by
  constructor
  · intro hu
    -- Nonnegativity of both summands forces the underlying `L¹(Ω)` norm to vanish.
    rw [norm_eq_normToL1_add_lpTotalVariation] at hu
    have hnorm_nonneg : 0 ≤ ‖u.toL1‖ := norm_nonneg _
    have htv_nonneg : 0 ≤ (VariationalRegularization.totalVariation u.toL1).toReal := by
      exact EReal.toReal_nonneg (totalVariation_nonneg u.toL1)
    have hzero : ‖u.toL1‖ = 0 := by
      linarith
    apply ext
    exact norm_eq_zero.mp hzero
  · rintro rfl
    exact norm_zero

/-- Real scalar multiplication scales the BV norm by `‖a‖`. -/
theorem norm_smul (a : ℝ) (u : BV(Ω)) : ‖a • u‖ = ‖a‖ * ‖u‖ := by
  -- Scale the two BV norm summands separately, then factor out `‖a‖`.
  calc
    ‖a • u‖
        = ‖(a • u).toL1‖ +
            (VariationalRegularization.totalVariation (a • u).toL1).toReal :=
          norm_eq_normToL1_add_lpTotalVariation (a • u)
    _ = ‖a‖ * ‖u.toL1‖ +
          ‖a‖ * (VariationalRegularization.totalVariation u.toL1).toReal := by
            rw [toL1_smul, _root_.norm_smul, totalVariation_toReal_smul, Real.norm_eq_abs]
    _ = ‖a‖ * (‖u.toL1‖ +
          (VariationalRegularization.totalVariation u.toL1).toReal) := by ring
    _ = ‖a‖ * ‖u‖ := by rw [norm_eq_normToL1_add_lpTotalVariation]

end BV

/-- The bounded-variation carrier `BV(Ω)` inherits its additive commutative group structure from
the underlying `L¹(Ω)` realization. -/
instance instAddCommGroupBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    AddCommGroup (BV(Ω)) :=
  Function.Injective.addCommGroup (fun u : BV(Ω) ↦ u.toL1) BV.toL1_injective
    BV.toL1_zero BV.toL1_add BV.toL1_neg BV.toL1_sub
    (fun u n ↦ BV.toL1_nsmul n u) (fun u z ↦ BV.toL1_zsmul z u)

/-- The bounded-variation carrier `BV(Ω)` inherits its real vector-space structure from the
underlying `L¹(Ω)` realization. -/
instance instModuleBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    Module ℝ (BV(Ω)) :=
  Function.Injective.module ℝ
    ⟨⟨fun u : BV(Ω) ↦ u.toL1, BV.toL1_zero⟩, BV.toL1_add⟩
    BV.toL1_injective
    BV.toL1_smul

/-- The bounded-variation carrier `BV(Ω)` carries the normed additive-group structure
defined by `BV.norm_def`. -/
instance instNormedAddCommGroupBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    NormedAddCommGroup (BV(Ω)) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun u ↦ ‖u‖
      map_zero' := BV.norm_zero
      add_le' := BV.norm_add_le
      neg' := BV.norm_neg
      eq_zero_of_map_eq_zero' := fun u hu ↦ (BV.norm_eq_zero_iff u).1 hu }

/-- The bounded-variation carrier `BV(Ω)` carries the normed real vector-space
structure compatible with the BV norm. -/
instance instNormedSpaceBV
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))} :
    NormedSpace ℝ (BV(Ω)) :=
  NormedSpace.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u
      norm_smul := BV.norm_smul
      norm_triangle := BV.norm_add_le
      norm_eq_zero_iff := BV.norm_eq_zero_iff }

namespace BV

variable {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}

/-- The radius of a zero-centered BV closed ball bounds the underlying `L¹(Ω)` norm. -/
theorem normToL1_le_of_mem_closedBall
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {R : ℝ}
    {u : BV Ω}
    (hu : u ∈ Metric.closedBall (0 : BV Ω) R) :
    ‖u.toL1‖ ≤ R := by
  -- Rewrite the closed-ball hypothesis to the BV norm bound and then use the contractive `toL1`
  -- projection.
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact (BV.normToL1_le u).trans hu

/-- The radius of a zero-centered BV closed ball bounds the real total variation. -/
theorem totalVariationToReal_le_of_mem_closedBall
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {R : ℝ}
    {u : BV Ω}
    (hu : u ∈ Metric.closedBall (0 : BV Ω) R) :
    (totalVariation u.toL1).toReal ≤ R := by
  -- The BV norm already dominates the total-variation contribution on the canonical carrier.
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  exact (BV.lpTotalVariationToReal_le_norm u).trans hu

/-- The radius of a zero-centered BV closed ball bounds both the underlying
`L¹(Ω)` norm and the real total variation. -/
theorem closedBall_normToL1_and_totalVariationToReal_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {R : ℝ}
    {u : BV Ω}
    (hu : u ∈ Metric.closedBall (0 : BV Ω) R) :
    ‖u.toL1‖ ≤ R ∧ (totalVariation u.toL1).toReal ≤ R := by
  -- Package the two radius bounds once so downstream analytic proofs can consume them together.
  exact ⟨normToL1_le_of_mem_closedBall hu, totalVariationToReal_le_of_mem_closedBall hu⟩

/-- The projection from `BV(Ω)` to its underlying real `L¹(Ω)` space is linear. -/
def toL1Linear : BV(Ω) →ₗ[ℝ] MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
  { toFun := BV.toL1
    map_add' := BV.toL1_add
    map_smul' := BV.toL1_smul }

/-- The linear projection sends a BV element to its underlying `L¹(Ω)` element. -/
@[simp]
theorem toL1Linear_apply (u : BV(Ω)) : toL1Linear u = u.toL1 := by
  change u.toL1 = u.toL1
  rfl

/-- The projection to the underlying `L¹(Ω)` space is continuous and linear for the BV norm,
with operator norm at most `1`. -/
def toL1ContinuousLinear : BV(Ω) →L[ℝ] MeasureTheory.Lp ℝ 1 (domainMeasure Ω) :=
  LinearMap.mkContinuous toL1Linear 1 fun u ↦ by
    change ‖u.toL1‖ ≤ 1 * ‖u‖
    simpa using BV.normToL1_le u

/-- The continuous linear projection sends a BV element to its underlying `L¹(Ω)` element. -/
@[simp]
theorem toL1ContinuousLinear_apply (u : BV(Ω)) : toL1ContinuousLinear u = u.toL1 := by
  change toL1Linear u = u.toL1
  exact toL1Linear_apply u

/-- The operator norm of the continuous linear projection from `BV(Ω)` to `L¹(Ω)` is at most
`1`. -/
theorem norm_toL1ContinuousLinear_le : ‖toL1ContinuousLinear (Ω := Ω)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [toL1ContinuousLinear_apply, one_mul] using BV.normToL1_le u

end BV

end VariationalRegularization
