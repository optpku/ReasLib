/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.AdicCompletion.LocalMap.Finite
public import stacks_project.Chap10.Example_10_119_5.CoefficientDVRCompletion

@[expose] public section

noncomputable section

universe u

open PowerSeries IsLocalRing
open AdicCompletion
open scoped Pointwise

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]

open scoped PthPowerSubfield

local notation "A" => finitePthPowerCoefficientSubring k p

-- Proof sketch: if `f ∈ A` then `R = A`, so the result comes from the DVR structure on `A`;
-- otherwise apply the one-dimensional Krull-Akizuki argument to the overring `R`.

-- Proof sketch: if `f ∈ A` then `R = A`, and otherwise `R` still sits between the DVR `A` and
-- the complete local ring `k[[x]]`, with maximal ideal induced by the `x`-adic valuation.

section AdjoinedRing

variable (f : PowerSeries k)

local notation "R" => finitePthPowerCoefficientAdjoinSubring k p f
local notation "ACompletion" => AdicCompletion (maximalIdeal ↥A) ↥A
local notation "RCompletion" => AdicCompletion (maximalIdeal ↥R) ↥R

/-- A nonzero element with a vanishing power certifies that the ambient ring is not reduced. -/
lemma not_isReduced_of_exists_ne_zero_pow_eq_zero
    {S : Type*} [MonoidWithZero S] {z : S} {n : ℕ}
    (hz : z ≠ 0) (hzpow : z ^ n = 0) :
    ¬ IsReduced S := by
  -- In a reduced ring, every nilpotent element must vanish.
  intro hred
  exact hz (eq_zero_of_pow_eq_zero hzpow)

/-- Helper for Chap10 Example 10 119 5: equality modulo the extended `I`-power makes the
ordinary quotient class lie in the corresponding `I`-adic multiple. -/
private lemma quotientClass_mem_pow_smul_of_eq_mod_mapPow
    {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] [Algebra A₀ B₀]
    (I : Ideal A₀) (n : ℕ) (x : B₀) (a : A₀)
    (h : Ideal.Quotient.mk ((Ideal.map (algebraMap A₀ B₀) I) ^ n) x =
      Ideal.Quotient.mk ((Ideal.map (algebraMap A₀ B₀) I) ^ n) (algebraMap A₀ B₀ a)) :
    (LinearMap.range (Algebra.linearMap A₀ B₀)).mkQ x ∈
      I ^ n • (⊤ : Submodule A₀ (B₀ ⧸ LinearMap.range (Algebra.linearMap A₀ B₀))) := by
  let Q : Submodule A₀ B₀ := LinearMap.range (Algebra.linearMap A₀ B₀)
  let q : B₀ →ₗ[A₀] B₀ ⧸ Q := Q.mkQ
  -- First read the quotient equality as membership in the extended ideal power.
  have hxsub : x - algebraMap A₀ B₀ a ∈ (Ideal.map (algebraMap A₀ B₀) I) ^ n := by
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h
  have hxsub' : x - algebraMap A₀ B₀ a ∈ Ideal.map (algebraMap A₀ B₀) (I ^ n) := by
    simpa [Ideal.map_pow] using hxsub
  have hxsmulB : x - algebraMap A₀ B₀ a ∈ I ^ n • (⊤ : Submodule A₀ B₀) := by
    simpa [Ideal.smul_top_eq_map] using hxsub'
  -- Push the `I`-multiple through the quotient map; the image of the top submodule is top.
  have hqmem : q (x - algebraMap A₀ B₀ a) ∈
      I ^ n • (⊤ : Submodule A₀ (B₀ ⧸ Q)) := by
    have hmap : q (x - algebraMap A₀ B₀ a) ∈
        (I ^ n • (⊤ : Submodule A₀ B₀)).map q := by
      exact ⟨x - algebraMap A₀ B₀ a, hxsmulB, rfl⟩
    rw [Submodule.map_smul''] at hmap
    rwa [Submodule.map_top, LinearMap.range_eq_top.mpr Q.mkQ_surjective] at hmap
  -- The base element dies in the quotient by the image of `A`, so the class of `x` is the same.
  have hbase : q (algebraMap A₀ B₀ a) = 0 := by
    change Q.mkQ (algebraMap A₀ B₀ a) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self (Algebra.linearMap A₀ B₀) a
  have hqeq : q (x - algebraMap A₀ B₀ a) = q x := by
    simp [map_sub, hbase]
  simpa [q, Q, hqeq] using hqmem

-- Proof sketch: if `f ∈ A` then `R = A`, whose Krull dimension is `1`; otherwise apply the
-- one-dimensional Krull-Akizuki argument to the overring `R` of the DVR `A`.

end AdjoinedRing
