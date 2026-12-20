/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

/-!
# Finite residue fields of finitely generated rings

Every nonzero element of a reduced, finitely generated ℤ-algebra has nonzero image in
some finite residue field. The Jacobson property gives a maximal ideal avoiding the
element, and its residue field is a finite extension of a prime field of positive
characteristic.
-/

@[expose] public section

universe u v

namespace Algebra.FiniteType

end Algebra.FiniteType

namespace MvPolynomial

end MvPolynomial

namespace Ideal

private theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ ?_
  by_cases hPzero : P = ⊥
  · subst P
    apply le_antisymm _ le_jacobson
    intro x hx
    by_contra hxbot
    have hxzero : x ≠ 0 := fun h ↦ hxbot (h ▸ zero_mem _)
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hpint := Nat.prime_iff_prime_int.mp hp
    let M : Ideal ℤ := span {(p : ℤ)}
    have hMprime : M.IsPrime := (span_singleton_prime hpint.ne_zero).mpr hpint
    have hMzero : M ≠ ⊥ := by simpa [M] using hpint.ne_zero
    have hM := Ring.HasFiniteQuotients.maximalOfPrime hMzero
    have hxM : x ∈ M := (show (⊥ : Ideal ℤ).jacobson ≤ M from
      sInf_le ⟨bot_le, hM⟩) hx
    have hdiv : (p : ℤ) ∣ x := mem_span_singleton.mp hxM
    have hle := Int.natAbs_le_of_dvd_ne_zero hdiv hxzero
    exact (Nat.not_lt_of_ge (by simpa using hle)) hpgt
  · exact @jacobson_eq_self_of_isMaximal ℤ _ P
      (Ring.HasFiniteQuotients.maximalOfPrime hPzero)

/-- Every nonzero element of a reduced commutative ring of finite type over `ℤ`
survives in the quotient by some maximal ideal with finite residue field. -/
theorem exists_isMaximal_notMem_finite_quotient {R : Type u} [CommRing R] [IsReduced R]
    [Algebra ℤ R] [Algebra.FiniteType ℤ R] (x : R) (hx : x ≠ 0) :
    ∃ M : Ideal R, M.IsMaximal ∧ x ∉ M ∧ Finite (R ⧸ M) := by
  have hZ := int_isJacobsonRing
  have hR : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  have havoid : ∃ M : Ideal R, M.IsMaximal ∧ x ∉ M := by
    by_contra! h
    apply hx
    have hrad : (⊥ : Ideal R).jacobson = ⊥ := hR.out isRadical_bot
    have hmem : x ∈ (⊥ : Ideal R).jacobson := mem_sInf.mpr fun M hM ↦ h M hM.2
    simpa only [hrad, Submodule.mem_bot] using hmem
  obtain ⟨M, hM, hxM⟩ := havoid
  refine ⟨M, hM, hxM, ?_⟩
  let residueField := Ideal.Quotient.field M
  have hfinite := @finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ M) _ residueField _ hZ _
  let f : ℤ →+* R ⧸ M := algebraMap ℤ (R ⧸ M)
  let K := RingHom.ker f
  have hK : K.IsMaximal :=
    @Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ _ (R ⧸ M) residueField _
      (Algebra.IsIntegral.of_finite (R := ℤ) (B := R ⧸ M))
  have hKfinite : Finite (ℤ ⧸ K) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ring.ne_bot_of_isMaximal_of_not_isField hK Int.not_isField)
  let g : ℤ ⧸ K →+* R ⧸ M := Ideal.Quotient.lift K f fun _ hxK ↦ hxK
  have hcomp : g.comp (Ideal.Quotient.mk K) = f := RingHom.ext_int _ _
  have hf : f.Finite := RingHom.finite_algebraMap.mpr hfinite
  have hg : g.Finite := RingHom.Finite.of_comp_finite (hcomp.symm ▸ hf)
  exact @Module.finite_of_finite (ℤ ⧸ K) (R ⧸ M) _ _ g.toAlgebra.toModule hKfinite hg

end Ideal
