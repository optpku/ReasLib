/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/FieldTheory/Separable.lean
-/

module

import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Separable
public import ReasLib.FieldTheory.Frobenius.Polynomial

/-! # Separable roots and the Frobenius image
-/

@[expose] public section

open Polynomial AdjoinRoot

/-- **Stacks 031V** (part 2 — the general statement).
Let `K` be a field of characteristic `p > 0`, `L/K` a field extension, and `x ∈ L`.
If `f ∈ K[X]` satisfies
  (a) `x` is a root of `f`,
  (b) `f` is a separable polynomial, and
  (c) every coefficient of `f` is a `p`-th power in `K`,
then `x` is a `p`-th power in `L`. -/
@[stacks 031V "2, without assuming L/K separable"]
theorem Polynomial.Separable.exists_pow_eq_of_coeff {p : ℕ}
    {K L : Type*} [Field K] [CharP K p] [Field L] [Algebra K L] {x : L} {f : Polynomial K}
    (h₁ : f.Separable) (h₂ : f.aeval x = 0) (h₃ : ∀ i, ∃ b : K, b ^ p = f.coeff i) :
    ∃ y, y ^ p = x := by
  by_contra! hx
  have hp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right <| fun hp0 ↦ by
    simpa [hp0] using h₃ (f.natDegree + 1)
  have := Fact.mk hp
  have := charP_of_injective_algebraMap' K (A := L) p
  obtain ⟨f, rfl⟩ : f ∈ lifts (frobenius K p) := by simpa [lifts_iff_coeff_lifts, frobenius_def]
  rw [coe_mapRingHom] at h₁ h₂
  rw [separable_map, ← separable_map (algebraMap K L)] at h₁
  have := Fact.mk (X_pow_sub_C_irreducible_of_prime hp hx)
  set y := AdjoinRoot.root (X ^ p - C x)
  have := charP_of_injective_algebraMap' L (A := AdjoinRoot (X ^ p - C x)) p
  have hyx : y ^ p = x := by
    have := eval₂_root (X ^ p - C x)
    simpa [eval₂_sub, sub_eq_zero]
  have hmy : minpoly L y = X ^ p - C x := by
    simp [y, minpoly_root (X_pow_sub_C_ne_zero hp.pos _), leadingCoeff_X_pow_sub_C hp.pos]
  have hfy : f.aeval y = 0 := eq_zero_of_pow_eq_zero (n := p) <| by
    rw [← frobenius_def p (f.aeval y),
      map_aeval_eq_aeval_map (φ := frobenius K p) (by ext; simp [frobenius_def]),
      frobenius_def, hyx, ← coe_ofAlgHom (S := K), aeval_algHom, AlgHom.comp_apply, h₂, map_zero]
  have hdvd : X ^ p - C x ∣ f.map (algebraMap K L) :=
    hmy ▸ minpoly.dvd _ _ (by simpa [aeval_map_algebraMap])
  replace h₁ := h₁.of_dvd hdvd
  have hx0 : x ≠ 0 := fun hx0 ↦ hx 0 (by simp [hx0, hp.ne_zero])
  rw [X_pow_sub_C_separable_iff hp.pos hx0] at h₁
  exact h₁ (CharP.cast_eq_zero _ _)

/-- Specialisation of `Polynomial.Separable.exists_pow_eq_of_coeff` to the minimal polynomial:
let `K` be a field of characteristic `p > 0` and `L/K` a field extension. If `x ∈ L` is
separable over `K` and every coefficient of the minimal polynomial of `x` over `K` is a
`p`-th power in `K`, then `x` is a `p`-th power in `L`. -/
theorem IsSeparable.exists_pow_eq_of_minpoly_coeff {p : ℕ}
    {K : Type*} [Field K] [CharP K p] {L : Type*} [Field L] [Algebra K L]
    {x : L} (h₁ : IsSeparable K x) (h₂ : ∀ i, ∃ b : K, b ^ p = (minpoly K x).coeff i) :
    ∃ y, y ^ p = x :=
  h₁.exists_pow_eq_of_coeff (minpoly.aeval _ _) h₂

/-- **Stacks 031V** (part 1).
Let `K` be a field of characteristic `p > 0`, `L/K` a separable extension, and `x ∈ L`.
If every coefficient of the minimal polynomial of `x` over `K` is a `p`-th power in `K`,
then `x` is a `p`-th power in `L`. -/
@[stacks 031V "1"]
theorem exists_pow_eq_of_minpoly_coeff_of_separable {p : ℕ}
    {K : Type*} [Field K] [CharP K p] {L : Type*} [Field L] [Algebra K L] [Algebra.IsSeparable K L]
    {x : L} (h₁ : ∀ i, ∃ b : K, b ^ p = (minpoly K x).coeff i) :
    ∃ y, y ^ p = x :=
  (Algebra.IsSeparable.isSeparable K x).exists_pow_eq_of_minpoly_coeff h₁

/-- A `p`th root of a root of a separable polynomial in the Frobenius image
belongs to any intermediate field containing its `p`th power. -/
theorem Polynomial.Separable.mem_intermediateField_of_pow_eq
    {F : Type*} {A : Type*}
    [Field F] [Field A] [Algebra F A]
    (L : IntermediateField F A)
    {p : ℕ} [Fact p.Prime] [CharP F p]
    {α β : A} {P : Polynomial F}
    (hβ : β ^ p = α)
    (hαL : α ∈ L)
    (hPsep : P.Separable)
    (hPα : Polynomial.aeval α P = 0)
    (hmap : P ∈ Polynomial.Frobenius.range F p) :
    β ∈ L := by
  have : CharP A p := charP_of_injective_algebraMap (algebraMap F A).injective p
  let αL : L := ⟨α, hαL⟩
  have hPαL : Polynomial.aeval αL P = 0 := by
    apply (algebraMap L A).injective
    have h_eval :
        (algebraMap L A) ((Polynomial.aeval αL) P) = Polynomial.aeval α P := by
      simpa [αL] using
        (Polynomial.aeval_algHom_apply (L.val.restrictScalars F) αL P).symm
    exact h_eval.trans hPα
  have hc : ∀ i, ∃ b : F, b ^ p = P.coeff i := by
    obtain ⟨Q, rfl⟩ := hmap
    exact fun i ↦ ⟨Q.coeff i, by simp [Polynomial.coe_mapRingHom, frobenius_def]⟩
  obtain ⟨γ, hγ⟩ := hPsep.exists_pow_eq_of_coeff hPαL hc
  have hγA : (γ : A) ^ p = α := by
    simpa [αL] using congrArg (fun z : L ↦ (z : A)) hγ
  have hβ_eq : β = γ := by
    exact (frobenius A p).injective (by simp [frobenius_def, hβ, hγA])
  exact hβ_eq.symm ▸ γ.2
