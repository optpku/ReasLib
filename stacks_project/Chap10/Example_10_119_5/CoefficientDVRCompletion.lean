/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Example_10_119_5.CoefficientSubring
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.KrullDimension.PID
public import ReasLib.RingTheory.AdicCompletion.LocalMap

@[expose] public section

noncomputable section

universe u

open PowerSeries IsLocalRing
open AdicCompletion
open scoped Pointwise

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]

open scoped PthPowerSubfield

local notation "A" => finitePthPowerCoefficientSubring k p

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: inverse coefficients of a series with nonzero constant
coefficient still lie in the same coefficient-generated intermediate field. -/
lemma coeff_inv_mem_coefficientAdjoinOverPthPowers {f : PowerSeries k}
    (hf0 : PowerSeries.constantCoeff f ≠ 0) (n : ℕ) :
    PowerSeries.coeff n f⁻¹ ∈ coefficientAdjoinOverPthPowers k p f := by
  -- Lift `f` to a power series over its generated coefficient field.
  let L := coefficientAdjoinOverPthPowers k p f
  let fL : PowerSeries L := PowerSeries.mk fun n ↦
    ⟨PowerSeries.coeff n f, coeff_mem_coefficientAdjoinOverPthPowers k p f n⟩
  have hfL_map : PowerSeries.map L.val.toRingHom fL = f := by
    ext m
    simp [fL, PowerSeries.coeff_map]
  have hfL0 : PowerSeries.constantCoeff fL ≠ 0 := by
    intro h
    apply hf0
    have hval := congrArg (fun x : L => (x : k)) h
    simpa [fL, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hval
  -- Inversion commutes with the inclusion after checking the defining inverse equation.
  have hmap_inv : PowerSeries.map L.val.toRingHom fL⁻¹ = f⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hf0]
    rw [← hfL_map]
    simpa using
      congrArg (fun φ : PowerSeries L ↦ PowerSeries.map L.val.toRingHom φ)
        (PowerSeries.inv_mul_cancel fL hfL0)
  have hcoeff : L.val.toRingHom (PowerSeries.coeff n fL⁻¹) = PowerSeries.coeff n f⁻¹ := by
    calc
      L.val.toRingHom (PowerSeries.coeff n fL⁻¹) =
          PowerSeries.coeff n (PowerSeries.map L.val.toRingHom fL⁻¹) := by
        simp [PowerSeries.coeff_map]
      _ = PowerSeries.coeff n f⁻¹ := by rw [hmap_inv]
  -- The coefficient of the lifted inverse is an element of `L`, so its image is in `L`.
  exact hcoeff ▸ (PowerSeries.coeff n fL⁻¹).2

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: coefficient-field finiteness is closed under inverses
of power series with nonzero constant coefficient. -/
lemma hasFinitePthPowerCoefficientField_inv_of_constantCoeff_ne_zero {f : PowerSeries k}
    (hf : HasFinitePthPowerCoefficientField k p f)
    (hf0 : PowerSeries.constantCoeff f ≠ 0) :
    HasFinitePthPowerCoefficientField k p f⁻¹ := by
  -- Use the same generated intermediate field and the coefficientwise inverse-closure lemma.
  let L := coefficientAdjoinOverPthPowers k p f
  letI : FiniteDimensional (k^[p]) L := hf
  exact hasFinitePthPowerCoefficientField_of_coeff_mem k p f⁻¹ L
    (coeff_inv_mem_coefficientAdjoinOverPthPowers k p hf0)

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: an ambient power-series unit lying in the coefficient
subring is a unit of the coefficient subring. -/
lemma finitePthPowerCoefficientSubring_isUnit_of_constantCoeff_ne_zero {f : PowerSeries k}
    (hf : f ∈ A) (hf0 : PowerSeries.constantCoeff f ≠ 0) :
    IsUnit (⟨f, hf⟩ : ↥A) := by
  -- The inverse also lies in `A`, so the ambient inverse equations define a subtype unit.
  have hinv : f⁻¹ ∈ A :=
    hasFinitePthPowerCoefficientField_inv_of_constantCoeff_ne_zero k p hf hf0
  refine ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (PowerSeries.mul_inv_cancel f hf0)
  · exact Subtype.ext (PowerSeries.inv_mul_cancel f hf0)

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the power-series uniformizer remains irreducible in the
coefficient subring. -/
lemma finitePthPowerCoefficientSubring_X_irreducible :
    Irreducible (⟨PowerSeries.X, X_mem_finitePthPowerCoefficientSubring k p⟩ : ↥A) := by
  -- Test unit and factorization questions after embedding the subtype into `k[[X]]`.
  refine ⟨?_, ?_⟩
  · intro hunit
    have hamb : IsUnit (PowerSeries.X : PowerSeries k) := by
      rcases hunit with ⟨u, hu⟩
      refine ⟨Units.map (algebraMap ↥A (PowerSeries k)) u, ?_⟩
      exact congrArg (fun z : ↥A => (z : PowerSeries k)) hu
    exact PowerSeries.X_irreducible.not_isUnit hamb
  · intro a b hfactor
    have hamb : (PowerSeries.X : PowerSeries k) = (a : PowerSeries k) * (b : PowerSeries k) := by
      exact congrArg (fun z : ↥A => (z : PowerSeries k)) hfactor
    rcases PowerSeries.X_irreducible.isUnit_or_isUnit hamb with ha | hb
    · left
      have ha0 : PowerSeries.constantCoeff (a : PowerSeries k) ≠ 0 :=
        (PowerSeries.isUnit_iff_constantCoeff.mp ha).ne_zero
      exact finitePthPowerCoefficientSubring_isUnit_of_constantCoeff_ne_zero k p a.2 ha0
    · right
      have hb0 : PowerSeries.constantCoeff (b : PowerSeries k) ≠ 0 :=
        (PowerSeries.isUnit_iff_constantCoeff.mp hb).ne_zero
      exact finitePthPowerCoefficientSubring_isUnit_of_constantCoeff_ne_zero k p b.2 hb0

-- Proof sketch: use the `x`-adic valuation on `k[[x]]`; the coefficient-field finiteness
-- condition is preserved under the valuation-ring operations, and the resulting subring is exactly
-- the valuation ring of the induced discrete valuation.
omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: elements of the coefficient subring factor as a unit
times a power of the uniformizer `X`. -/
lemma finitePthPowerCoefficientSubring_hasUnitMulPowIrreducibleFactorization :
    IsDiscreteValuationRing.HasUnitMulPowIrreducibleFactorization ↥A := by
  -- Use the same uniformizer as `k[[X]]` and keep the unit factor inside `A`.
  let ϖ : ↥A := ⟨PowerSeries.X, X_mem_finitePthPowerCoefficientSubring k p⟩
  refine ⟨ϖ, finitePthPowerCoefficientSubring_X_irreducible k p, ?_⟩
  intro x hx
  have hx_ambient : (x : PowerSeries k) ≠ 0 := by
    intro hzero
    apply hx
    exact Subtype.ext hzero
  let uSeries : PowerSeries k := PowerSeries.divXPowOrder (x : PowerSeries k)
  have hu_mem : uSeries ∈ A :=
    divXPowOrder_mem_finitePthPowerCoefficientSubring k p x.2
  have hu0 : PowerSeries.constantCoeff uSeries ≠ 0 := by
    have hdiv :
        PowerSeries.constantCoeff
            (PowerSeries.divXPowOrder (x : PowerSeries k)) ≠ 0 := by
      intro hzero
      exact hx_ambient (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hzero)
    simpa [uSeries] using hdiv
  obtain ⟨u, hu⟩ :=
    finitePthPowerCoefficientSubring_isUnit_of_constantCoeff_ne_zero k p hu_mem hu0
  -- The ambient `X`-adic factorization becomes an equality in the subtype by extensionality.
  refine ⟨(x : PowerSeries k).order.toNat, ⟨u, ?_⟩⟩
  exact Subtype.ext <| by
    simpa [ϖ, uSeries, hu] using
      (PowerSeries.X_pow_order_mul_divXPowOrder (f := (x : PowerSeries k)))

omit [Fact p.Prime] in
/-- The coefficient subring `A` is a discrete valuation ring. -/
theorem finitePthPowerCoefficientSubring_isDiscreteValuationRing :
    IsDiscreteValuationRing ↥A := by
  -- The source DVR argument is exactly the unit-times-uniformizer-power criterion.
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    (finitePthPowerCoefficientSubring_hasUnitMulPowIrreducibleFactorization k p)

/-- The coefficient subring inherits its canonical discrete valuation ring structure. -/
instance : IsDiscreteValuationRing ↥A :=
  finitePthPowerCoefficientSubring_isDiscreteValuationRing k p

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the coefficient DVR has Krull dimension one. -/
lemma finitePthPowerCoefficientSubring_ringKrullDim_eq_one :
    ringKrullDim ↥A = 1 := by
  -- A DVR is a non-field PID, so mathlib's PID dimension theorem applies.
  exact IsPrincipalIdealRing.ringKrullDim_eq_one ↥A
    (IsDiscreteValuationRing.not_isField (R := ↥A))

/-- The induced fraction-field algebra `Frac(A) → Frac(k[[x]])`. -/
noncomputable instance finitePthPowerCoefficientSubring_fractionRingAlgebra :
    Algebra (FractionRing ↥A) (FractionRing (PowerSeries k)) :=
  RingHom.toAlgebra
    (IsFractionRing.map
      (show Function.Injective (algebraMap ↥A (PowerSeries k)) from fun _ _ h ↦ Subtype.ext h))

-- Proof sketch: every ambient power series is integral over `A` because its `p`th power lies in
-- `A`; injectivity of the subtype map then makes the integral inclusion a local homomorphism.

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: coefficient-field finiteness is stable under shifting
the coefficient sequence. -/
lemma hasFinitePthPowerCoefficientField_shift {f : PowerSeries k}
    (hf : HasFinitePthPowerCoefficientField k p f) (n : ℕ) :
    HasFinitePthPowerCoefficientField k p
      (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) f) := by
  -- The shifted coefficients are still coefficients of the original finite generated field.
  let L := coefficientAdjoinOverPthPowers k p f
  letI : FiniteDimensional (k^[p]) L := hf
  exact hasFinitePthPowerCoefficientField_of_coeff_mem k p
    (PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) f) L (by
      intro i
      simpa [PowerSeries.coeff_mk] using
        coeff_mem_coefficientAdjoinOverPthPowers k p f (i + n))

/-- Helper for Chap10 Example 10 119 5: membership in `(X)^n` is detected by vanishing of the
first `n` coefficients of a power series. -/
private lemma coefficientPowerSeries_mem_span_X_pow_iff_coeff_eq_zero
    (n : ℕ) (f : PowerSeries k) :
    f ∈ (Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))) ^ n ↔
      ∀ m, m < n → PowerSeries.coeff m f = 0 := by
  -- Rewrite `(X)^n` as a principal ideal and use the standard divisibility criterion.
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

/-- Helper for Chap10 Example 10 119 5: congruence modulo `(X)^n` is coefficientwise equality
below degree `n`. -/
private lemma coefficientPowerSeries_smodEq_span_X_pow_iff_coeff_eq
    (n : ℕ) (f g : PowerSeries k) :
    f ≡ g
      [SMOD ((Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))) ^ n •
        (⊤ : Submodule (PowerSeries k) (PowerSeries k)))] ↔
      ∀ m, m < n → PowerSeries.coeff m f = PowerSeries.coeff m g := by
  -- Convert modular equality to membership of the difference and read off coefficients.
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top,
    coefficientPowerSeries_mem_span_X_pow_iff_coeff_eq_zero (k := k) (n := n) (f := f - g)]
  constructor
  · intro h m hm
    simpa [sub_eq_zero] using h m hm
  · intro h m hm
    simpa [h m hm] using h m hm

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the maximal-ideal filtration on `A` is the ambient
coefficientwise `X`-adic filtration. -/
lemma finitePthPowerCoefficientSubring_mem_maximalIdeal_pow_iff_coeff_eq_zero
    (a : ↥A) (n : ℕ) :
    a ∈ (maximalIdeal ↥A) ^ n ↔
      ∀ m, m < n → PowerSeries.coeff m (a : PowerSeries k) = 0 := by
  -- Replace the maximal ideal of the DVR `A` by the span of the same uniformizer `X`.
  let ϖ : ↥A := ⟨PowerSeries.X, X_mem_finitePthPowerCoefficientSubring k p⟩
  have hmax : maximalIdeal ↥A = Ideal.span ({ϖ} : Set ↥A) :=
    (finitePthPowerCoefficientSubring_X_irreducible k p).maximalIdeal_eq
  constructor
  · intro ha
    -- Divisibility by the subtype uniformizer gives ambient divisibility by `X^n`.
    have hdiv : (PowerSeries.X : PowerSeries k) ^ n ∣ (a : PowerSeries k) := by
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      rcases ha with ⟨b, hb⟩
      refine ⟨(b : PowerSeries k), ?_⟩
      exact congrArg (fun z : ↥A ↦ (z : PowerSeries k)) hb
    exact (PowerSeries.X_pow_dvd_iff (R := k) (n := n) (φ := (a : PowerSeries k))).1 hdiv
  · intro hcoeff
    -- The coefficient vanishing writes the series as `X^n` times its shifted tail; the tail remains
    -- in `A` by the shift lemma.
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    let tail : PowerSeries k :=
      PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) (a : PowerSeries k)
    have htail_mem : tail ∈ A :=
      hasFinitePthPowerCoefficientField_shift k p a.2 n
    refine ⟨(⟨tail, htail_mem⟩ : ↥A), ?_⟩
    apply Subtype.ext
    have htrunc_zero : ((PowerSeries.trunc n (a : PowerSeries k) : Polynomial k) :
        PowerSeries k) = 0 := by
      ext m
      by_cases hm : m < n
      · simp [PowerSeries.coeff_trunc, hm, hcoeff m hm]
      · simp [PowerSeries.coeff_trunc, hm]
    have hdecomp := PowerSeries.eq_X_pow_mul_shift_add_trunc (R := k) n (a : PowerSeries k)
    have hamb : (a : PowerSeries k) = PowerSeries.X ^ n * tail := by
      simpa [tail, htrunc_zero] using hdecomp
    exact hamb

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: equality of ambient `X`-adic quotient classes for two
elements of `A` descends to equality in the corresponding quotient of `A`. -/
private lemma finitePthPowerCoefficientSubring_quotient_mk_eq_of_ambient {a b : ↥A} {n : ℕ}
    (h : Ideal.Quotient.mk ((maximalIdeal (PowerSeries k)) ^ n) (a : PowerSeries k) =
      Ideal.Quotient.mk ((maximalIdeal (PowerSeries k)) ^ n) (b : PowerSeries k)) :
    Ideal.Quotient.mk ((maximalIdeal ↥A) ^ n) a =
      Ideal.Quotient.mk ((maximalIdeal ↥A) ^ n) b := by
  -- Convert both quotient equalities to membership of the difference in the corresponding
  -- filtration, then use the coefficient-filtration bridge.
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at h ⊢
  rw [finitePthPowerCoefficientSubring_mem_maximalIdeal_pow_iff_coeff_eq_zero k p (a - b) n]
  have hamb : (a : PowerSeries k) - (b : PowerSeries k) ∈
      (Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))) ^ n := by
    simpa [PowerSeries.maximalIdeal_eq_span_X] using h
  exact
    (coefficientPowerSeries_mem_span_X_pow_iff_coeff_eq_zero (k := k) (n := n)
      (f := (a : PowerSeries k) - (b : PowerSeries k))).1 hamb

/-- Helper for Chap10 Example 10 119 5: the power-series ring is complete for the `(X)`-adic
topology. -/
private theorem coefficientPowerSeries_isAdicComplete_span_X :
    IsAdicComplete (Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k)))
      (PowerSeries k) := by
  -- Build the completion witness directly from stabilized coefficients.
  refine
    { haus' := ?_
      prec' := ?_ }
  · intro f h
    ext n
    have hmem :
        f ∈ (Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))) ^
          (n + 1) := by
      simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using h (n + 1)
    exact
      (coefficientPowerSeries_mem_span_X_pow_iff_coeff_eq_zero
        (k := k) (n := n + 1) (f := f)).1 hmem n (Nat.lt_succ_self n)
  · intro x h
    refine ⟨PowerSeries.mk (fun n ↦ PowerSeries.coeff n (x (n + 1))), ?_⟩
    intro n
    -- The Cauchy condition identifies every coefficient below `n` with its stabilized value.
    rw [coefficientPowerSeries_smodEq_span_X_pow_iff_coeff_eq (k := k) (n := n)]
    intro i hi
    have hmod :
        x (i + 1) ≡ x n
          [SMOD ((Ideal.span ({(PowerSeries.X : PowerSeries k)} : Set (PowerSeries k))) ^
            (i + 1) • (⊤ : Submodule (PowerSeries k) (PowerSeries k)))] :=
      h (Nat.succ_le_of_lt hi)
    have hstable :
        PowerSeries.coeff i (x (i + 1)) = PowerSeries.coeff i (x n) :=
      (coefficientPowerSeries_smodEq_span_X_pow_iff_coeff_eq
        (k := k) (n := i + 1) (f := x (i + 1)) (g := x n)).1
        hmod i (Nat.lt_succ_self i)
    simpa [PowerSeries.coeff_mk] using hstable.symm

section SourceFacing

local instance : IsAdicComplete (maximalIdeal (PowerSeries k)) (PowerSeries k) :=
  by
    -- The maximal ideal of `k[[X]]` is `(X)`, and the coefficientwise construction above is
    -- complete for that ideal.
    simpa [PowerSeries.maximalIdeal_eq_span_X] using
      coefficientPowerSeries_isAdicComplete_span_X (k := k)

-- Proof sketch: `A` is a discrete valuation subring of `k[[x]]` with the same uniformizer `x`,
-- so the maximal-ideal adic topology on `A` is the one induced from the `x`-adic topology on the
-- ambient complete DVR `k[[x]]`; completeness of `k[[x]]` then identifies it with the completion
-- of `A`.

end SourceFacing
