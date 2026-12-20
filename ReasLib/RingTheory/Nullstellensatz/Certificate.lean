/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Nullstellensatz certificates

A finite family of multivariate polynomials over a field has no common zero in
the algebraic closure exactly when a polynomial linear combination of the
family is equal to one. The module first identifies the existence of such a
certificate with the family generating the unit ideal, then applies Hilbert's
Nullstellensatz to relate that ideal to the common zero locus.
-/

open scoped BigOperators

public section

namespace MvPolynomial

variable {k : Type*} [Field k]

/-- A finite family of multivariate polynomials admits a certificate summing to one
if and only if the ideal it generates is the unit ideal. -/
theorem nullstellensatzCertificate_iff_span_eq_top {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    (∃ g : Fin m → MvPolynomial (Fin n) k, ∑ i, g i * f i = 1) ↔
      Ideal.span (Set.range f) = ⊤ := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]

/-- A finite polynomial family over a field has no common zero in the algebraic closure
if and only if it admits a certificate summing to one. -/
theorem hilbertNullstellensatz_iff_noCommonRoot {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) k) :
    (¬ ∃ x : Fin n → AlgebraicClosure k, ∀ i, aeval x (f i) = 0) ↔
      ∃ g : Fin m → MvPolynomial (Fin n) k, ∑ i, g i * f i = 1 := by
  classical
  rw [nullstellensatzCertificate_iff_span_eq_top]
  constructor
  · intro h
    by_contra hspan
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (Set.range f)
    have hspan' : I ≠ ⊤ := by
      simpa [I] using hspan
    have hzero : zeroLocus (AlgebraicClosure k) I ≠ ∅ := by
      intro hempty
      have hrad : I.radical = ⊤ := by
        calc
          I.radical = vanishingIdeal k (zeroLocus (AlgebraicClosure k) I) := by
            symm
            exact vanishingIdeal_zeroLocus_eq_radical I
          _ = ⊤ := by
            simpa [hempty] using
              (vanishingIdeal_empty :
                vanishingIdeal k (∅ : Set (Fin n → AlgebraicClosure k)) = ⊤)
      exact hspan' (Ideal.radical_eq_top.mp hrad)
    rcases Set.nonempty_iff_ne_empty.mpr hzero with ⟨x, hx⟩
    apply h
    refine ⟨x, ?_⟩
    rw [zeroLocus_span] at hx
    intro i
    exact hx (f i) ⟨i, rfl⟩
  · intro hcert hroot
    rcases hroot with ⟨x, hx⟩
    have hx' : x ∈ zeroLocus (AlgebraicClosure k) (Ideal.span (Set.range f)) := by
      rw [zeroLocus_span]
      intro p hp
      rcases hp with ⟨i, rfl⟩
      exact hx i
    have hx'' := hx'
    simp [hcert] at hx''

end MvPolynomial

end
