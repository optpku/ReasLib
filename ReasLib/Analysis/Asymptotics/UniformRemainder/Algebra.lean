/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Asymptotics.UniformRemainder
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.OrderClosed

/-!
# Algebra of uniform remainder estimates

Sums and differences of remainders of the same order add their bound
coefficients. Products and pointwise scalar actions multiply the
coefficients and add the orders. Taking norms preserves the estimate,
and division by a factor whose norm is uniformly bounded below by
`m > 0` preserves the order and divides the coefficient by `m`.

For bounds with a vanishing modulus, sums and differences use sums of
the moduli. A pair with the product norm uses their pointwise maximum.
-/

public section

open Filter
open scoped BigOperators Topology

namespace Asymptotics.IsUniformRemainderOn

universe u v w

/- ReasLib/Analysis/Asymptotics/UniformRemainder/Algebra.lean:
This module retains the eight uniform-remainder algebra laws from source project
DFP-ReasBook-4-32-1. -/
/-- Uniform remainder estimates of the same order are closed under pointwise addition. -/
theorem add {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    {R S : Θ → ℝ → E} {s : Set Θ} {C D q : ℝ}
    (hR : IsUniformRemainderOn R s C q) (hS : IsUniformRemainderOn S s D q) :
    IsUniformRemainderOn (fun θ ε ↦ R θ ε + S θ ε) s (C + D) q := by
  -- Transport both estimates to the common product filter and use the fixed-gauge sum rule.
  refine (isBigOWith_iff (fun θ ε ↦ R θ ε + S θ ε) s (C + D) q).mp ?_
  exact ((isBigOWith_iff R s C q).mpr hR).add ((isBigOWith_iff S s D q).mpr hS)

/-- The pointwise sum of finitely many uniform remainders on the same set and
of the same order has a bound coefficient equal to the sum of their coefficients. -/
theorem finsetSum
    {Θ : Type u} {ι : Type v} {E : Type w} [SeminormedAddCommGroup E]
    (u : Finset ι) {R : ι → Θ → ℝ → E} {s : Set Θ} {C : ι → ℝ} {q : ℝ}
    (hR : ∀ i ∈ u, IsUniformRemainderOn (R i) s (C i) q) :
    IsUniformRemainderOn (fun θ ε ↦ ∑ i ∈ u, R i θ ε) s
      (∑ i ∈ u, C i) q := by
  refine (isBigOWith_iff (fun θ ε ↦ ∑ i ∈ u, R i θ ε) s (∑ i ∈ u, C i) q).mp ?_
  have hsum : (∑ i ∈ u, fun z : Θ × ℝ ↦ R i z.1 z.2) =
      (fun z : Θ × ℝ ↦ ∑ i ∈ u, R i z.1 z.2) := by
    funext z
    simp only [Finset.sum_apply]
  rw [← hsum]
  exact IsBigOWith.sum (s := u) (C := C) (A := fun i (z : Θ × ℝ) ↦ R i z.1 z.2)
    (fun i hi ↦ (isBigOWith_iff (R i) s (C i) q).mpr (hR i hi))

/-- Uniform remainder estimates of the same order are closed under pointwise subtraction. -/
theorem sub {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    {R S : Θ → ℝ → E} {s : Set Θ} {C D q : ℝ}
    (hR : IsUniformRemainderOn R s C q) (hS : IsUniformRemainderOn S s D q) :
    IsUniformRemainderOn (fun θ ε ↦ R θ ε - S θ ε) s (C + D) q := by
  -- Transport both estimates to the common product filter and use the fixed-gauge difference rule.
  refine (isBigOWith_iff (fun θ ε ↦ R θ ε - S θ ε) s (C + D) q).mp ?_
  exact ((isBigOWith_iff R s C q).mpr hR).sub ((isBigOWith_iff S s D q).mpr hS)

/-- Multiplication by a fixed scalar scales a uniform remainder coefficient by its norm. -/
theorem const_smul {Θ : Type u} {𝕜 : Type v} {E : Type w} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {R : Θ → ℝ → E} {s : Set Θ}
    {C q : ℝ} (a : 𝕜) (hR : IsUniformRemainderOn R s C q) :
    IsUniformRemainderOn (fun θ ε ↦ a • R θ ε) s (‖a‖ * C) q := by
  -- The fixed-scalar asymptotic rule preserves the gauge and scales its coefficient.
  refine (isBigOWith_iff (fun θ ε ↦ a • R θ ε) s (‖a‖ * C) q).mp ?_
  exact ((isBigOWith_iff R s C q).mpr hR).const_smul_left a

/-- Pointwise scalar multiplication adds the orders and multiplies the coefficients of
uniform remainder estimates. -/
theorem smul {Θ : Type u} {𝕜 : Type v} {E : Type w} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {a : Θ → ℝ → 𝕜}
    {R : Θ → ℝ → E} {s : Set Θ} {C D p q : ℝ}
    (ha : IsUniformRemainderOn a s C p) (hR : IsUniformRemainderOn R s D q)
    (_hC : 0 ≤ C) (_hD : 0 ≤ D) (hp : 0 ≤ p) (_hq : 0 ≤ q) :
    IsUniformRemainderOn (fun θ ε ↦ a θ ε • R θ ε) s (C * D) (p + q) := by
  -- Multiply the filter estimates, then identify the product gauge with the summed exponent.
  refine (isBigOWith_iff (fun θ ε ↦ a θ ε • R θ ε) s (C * D) (p + q)).mp ?_
  have h := ((isBigOWith_iff a s C p).mpr ha).smul ((isBigOWith_iff R s D q).mpr hR)
  exact h.congr_right fun z ↦
    (Real.rpow_add_of_nonneg (abs_nonneg z.2) hp _hq).symm

/-- Pointwise multiplication adds the orders and multiplies the coefficients of uniform
remainder estimates. -/
theorem mul {Θ : Type u} {A : Type v} [SeminormedRing A] {R S : Θ → ℝ → A}
    {s : Set Θ} {C D p q : ℝ}
    (hR : IsUniformRemainderOn R s C p) (hS : IsUniformRemainderOn S s D q)
    (_hC : 0 ≤ C) (_hD : 0 ≤ D) (hp : 0 ≤ p) (_hq : 0 ≤ q) :
    IsUniformRemainderOn (fun θ ε ↦ R θ ε * S θ ε) s (C * D) (p + q) := by
  -- Multiply the filter estimates, then identify the product gauge with the summed exponent.
  refine (isBigOWith_iff (fun θ ε ↦ R θ ε * S θ ε) s (C * D) (p + q)).mp ?_
  have h := ((isBigOWith_iff R s C p).mpr hR).mul ((isBigOWith_iff S s D q).mpr hS)
  exact h.congr_right fun z ↦
    (Real.rpow_add_of_nonneg (abs_nonneg z.2) hp _hq).symm

/-- Taking norms preserves the coefficient and order of a uniform remainder estimate. -/
theorem norm {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    {R : Θ → ℝ → E} {s : Set Θ} {C q : ℝ} (hR : IsUniformRemainderOn R s C q) :
    IsUniformRemainderOn (fun θ ε ↦ ‖R θ ε‖) s C q := by
  -- The asymptotic norm-left equivalence leaves coefficient and gauge unchanged.
  refine (isBigOWith_iff (fun θ ε ↦ ‖R θ ε‖) s C q).mp ?_
  exact ((isBigOWith_iff R s C q).mpr hR).norm_left

/-- A finite pointwise product in a seminormed ring whose norm fixes one has the product
coefficient and sum order of its factors. -/
theorem finsetProd {Θ : Type u} {ι : Type v} {A : Type w} [SeminormedCommRing A]
    [NormOneClass A]
    (u : Finset ι) {R : ι → Θ → ℝ → A} {s : Set Θ} {C q : ι → ℝ}
    (hR : ∀ i ∈ u, IsUniformRemainderOn (R i) s (C i) (q i))
    (hC : ∀ i ∈ u, 0 ≤ C i) (hq : ∀ i ∈ u, 0 ≤ q i) :
    IsUniformRemainderOn (fun θ ε ↦ ∏ i ∈ u, R i θ ε) s
      (∏ i ∈ u, C i) (∑ i ∈ u, q i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      -- The empty product is the constant one, bounded by the order-zero gauge.
      refine (isBigOWith_iff (fun θ ε ↦ ∏ i ∈ ∅, R i θ ε) s
        (∏ i ∈ ∅, C i) (∑ i ∈ ∅, q i)).mp ?_
      refine IsBigOWith.of_bound (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [Finset.prod_empty, Finset.sum_empty, norm_one, Real.rpow_zero, one_mul, le_refl]
  | @insert i u hi ih =>
      have huR : IsUniformRemainderOn (fun θ ε ↦ ∏ j ∈ u, R j θ ε) s
          (∏ j ∈ u, C j) (∑ j ∈ u, q j) :=
        ih (fun j hj ↦ hR j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hC j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
      -- Insert the new factor using the binary product theorem and its accumulated side conditions.
      have hprod := mul (hR i (Finset.mem_insert_self i u)) huR
        (hC i (Finset.mem_insert_self i u))
        (Finset.prod_nonneg fun j hj ↦ hC j (Finset.mem_insert_of_mem hj))
        (hq i (Finset.mem_insert_self i u))
        (Finset.sum_nonneg fun j hj ↦ hq j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using hprod

/-- Division by a factor with a uniform eventual positive norm lower bound preserves a
uniform remainder estimate. -/
theorem div {Θ : Type u} {𝕜 : Type v} [NormedDivisionRing 𝕜]
    {R D : Θ → ℝ → 𝕜} {s : Set Θ} {C q m : ℝ}
    (hR : IsUniformRemainderOn R s C q) (hm : 0 < m)
    (hD : ∀ᶠ z in principal s ×ˢ 𝓝 0, m ≤ ‖D z.1 z.2‖) :
    IsUniformRemainderOn (fun θ ε ↦ R θ ε / D θ ε) s (C / m) q := by
  -- Move to the product filter so the numerator and denominator bounds can be intersected.
  refine (isBigOWith_iff (fun θ ε ↦ R θ ε / D θ ε) s (C / m) q).mp ?_
  have hR' := (isBigOWith_iff R s C q).mpr hR
  refine IsBigOWith.of_bound ?_
  filter_upwards [hR'.bound, hD] with z hzR hzD
  have hzR' : ‖R z.1 z.2‖ ≤ C * |z.2| ^ q := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) q)] using hzR
  have hDpos : 0 < ‖D z.1 z.2‖ := hm.trans_le hzD
  have hnum : 0 ≤ C * |z.2| ^ q := (norm_nonneg _).trans hzR'
  calc
    ‖R z.1 z.2 / D z.1 z.2‖ = ‖R z.1 z.2‖ / ‖D z.1 z.2‖ := norm_div _ _
    _ ≤ (C * |z.2| ^ q) / ‖D z.1 z.2‖ :=
      div_le_div_of_nonneg_right hzR' (norm_nonneg _)
    _ ≤ (C * |z.2| ^ q) / m := div_le_div_of_nonneg_left hnum hm hzD
    _ = (C / m) * |z.2| ^ q := (div_mul_eq_mul_div₀ C (|z.2| ^ q) m).symm
    _ = (C / m) * ‖|z.2| ^ q‖ := congrArg (fun t : ℝ ↦ (C / m) * t)
      (Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) q)).symm

end Asymptotics.IsUniformRemainderOn

namespace Asymptotics.IsUniformRemainderModulusOn

universe u v w

/-- The identically zero function is a uniform remainder modulus for the zero remainder
on any set, for any order and radius. -/
theorem zero
    {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    (s : Set Θ) (q η₀ : ℝ) :
    IsUniformRemainderModulusOn (fun _ : Θ ↦ fun _ : ℝ ↦ (0 : E)) s q η₀
      (fun _ ↦ 0) := by
  rw [spec]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η _
    exact le_rfl
  · intro η _ ξ _ _
    exact le_rfl
  · exact tendsto_const_nhds
  · intro θ _ η _ ε _ _
    simp only [norm_zero, zero_mul, le_refl]

/-- For two remainders on the same set, with the same order and radius, the pointwise
sum of their moduli is a uniform remainder modulus for their sum. -/
theorem add
    {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    {R S : Θ → ℝ → E} {s : Set Θ} {q η₀ : ℝ} {ωR ωS : ℝ → ℝ}
    (hR : IsUniformRemainderModulusOn R s q η₀ ωR)
    (hS : IsUniformRemainderModulusOn S s q η₀ ωS) :
    IsUniformRemainderModulusOn (fun θ ε ↦ R θ ε + S θ ε) s q η₀
      (fun η ↦ ωR η + ωS η) := by
  rw [spec] at hR hS ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη
    exact add_nonneg (hR.1 η hη) (hS.1 η hη)
  · intro η hη ξ hξ hηξ
    exact add_le_add (hR.2.1 hη hξ hηξ) (hS.2.1 hη hξ hηξ)
  · simpa only [add_zero] using hR.2.2.1.add hS.2.2.1
  · intro θ hθ η hη ε hε hεη
    have hRbound := hR.2.2.2 θ hθ η hη ε hε hεη
    have hSbound := hS.2.2.2 θ hθ η hη ε hε hεη
    calc
      ‖R θ ε + S θ ε‖ ≤ ‖R θ ε‖ + ‖S θ ε‖ := norm_add_le _ _
      _ ≤ ωR η * |ε| ^ q + ωS η * |ε| ^ q := add_le_add hRbound hSbound
      _ = (ωR η + ωS η) * |ε| ^ q := (add_mul _ _ _).symm

/-- For two remainders on the same set, with the same order and radius, the pointwise
sum of their moduli is a uniform remainder modulus for their difference. -/
theorem sub
    {Θ : Type u} {E : Type v} [SeminormedAddCommGroup E]
    {R S : Θ → ℝ → E} {s : Set Θ} {q η₀ : ℝ} {ωR ωS : ℝ → ℝ}
    (hR : IsUniformRemainderModulusOn R s q η₀ ωR)
    (hS : IsUniformRemainderModulusOn S s q η₀ ωS) :
    IsUniformRemainderModulusOn (fun θ ε ↦ R θ ε - S θ ε) s q η₀
      (fun η ↦ ωR η + ωS η) := by
  rw [spec] at hR hS ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη
    exact add_nonneg (hR.1 η hη) (hS.1 η hη)
  · intro η hη ξ hξ hηξ
    exact add_le_add (hR.2.1 hη hξ hηξ) (hS.2.1 hη hξ hηξ)
  · simpa only [add_zero] using hR.2.2.1.add hS.2.2.1
  · intro θ hθ η hη ε hε hεη
    have hRbound := hR.2.2.2 θ hθ η hη ε hε hεη
    have hSbound := hS.2.2.2 θ hθ η hη ε hε hεη
    calc
      ‖R θ ε - S θ ε‖ ≤ ‖R θ ε‖ + ‖S θ ε‖ := norm_sub_le _ _
      _ ≤ ωR η * |ε| ^ q + ωS η * |ε| ^ q := add_le_add hRbound hSbound
      _ = (ωR η + ωS η) * |ε| ^ q := (add_mul _ _ _).symm

/-- For two remainders on the same set, with the same order and radius, the pointwise
maximum of their moduli is a uniform remainder modulus for their pointwise pair. -/
theorem prod
    {Θ : Type u} {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {R : Θ → ℝ → E} {S : Θ → ℝ → F} {s : Set Θ} {q η₀ : ℝ}
    {ωR ωS : ℝ → ℝ}
    (hR : IsUniformRemainderModulusOn R s q η₀ ωR)
    (hS : IsUniformRemainderModulusOn S s q η₀ ωS) :
    IsUniformRemainderModulusOn (fun θ ε ↦ (R θ ε, S θ ε)) s q η₀
      (fun η ↦ max (ωR η) (ωS η)) := by
  rw [spec] at hR hS ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η hη
    exact (hR.1 η hη).trans (le_max_left (ωR η) (ωS η))
  · intro η hη ξ hξ hηξ
    exact max_le_max (hR.2.1 hη hξ hηξ) (hS.2.1 hη hξ hηξ)
  · simpa only [max_self] using hR.2.2.1.max hS.2.2.1
  · intro θ hθ η hη ε hε hεη
    have hRbound := hR.2.2.2 θ hθ η hη ε hε hεη
    have hSbound := hS.2.2.2 θ hθ η hη ε hε hεη
    have hpow : 0 ≤ |ε| ^ q := Real.rpow_nonneg (abs_nonneg ε) q
    rw [Prod.norm_def]
    apply max_le
    · exact hRbound.trans
        (mul_le_mul_of_nonneg_right (le_max_left (ωR η) (ωS η)) hpow)
    · exact hSbound.trans
        (mul_le_mul_of_nonneg_right (le_max_right (ωR η) (ωS η)) hpow)

/-- For a finite family of remainders on a common set, order, and radius, the pointwise
sum of their moduli is a uniform remainder modulus for the finite sum. -/
theorem finsetSum
    {Θ : Type u} {ι : Type v} {E : Type*} [SeminormedAddCommGroup E]
    (u : Finset ι) {R : ι → Θ → ℝ → E} {s : Set Θ} {q η₀ : ℝ}
    {ω : ι → ℝ → ℝ}
    (hR : ∀ i ∈ u, IsUniformRemainderModulusOn (R i) s q η₀ (ω i)) :
    IsUniformRemainderModulusOn (fun θ ε ↦ ∑ i ∈ u, R i θ ε) s q η₀
      (fun η ↦ ∑ i ∈ u, ω i η) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (zero (E := E) s q η₀)
  | @insert i u hi ih =>
      have hsum : IsUniformRemainderModulusOn
          (fun θ ε ↦ ∑ j ∈ u, R j θ ε) s q η₀
          (fun η ↦ ∑ j ∈ u, ω j η) :=
        ih (fun j hj ↦ hR j (Finset.mem_insert_of_mem hj))
      have hinsert : IsUniformRemainderModulusOn (R i) s q η₀ (ω i) :=
        hR i (Finset.mem_insert_self i u)
      have hadd := add hinsert hsum
      simpa only [Finset.sum_insert hi] using hadd

end Asymptotics.IsUniformRemainderModulusOn
