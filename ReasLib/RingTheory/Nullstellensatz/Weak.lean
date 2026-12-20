/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Nullstellensatz

/-! # Closed points of finite type algebras over algebraically closed fields -/

public section

open Ideal

/-- Weak Nullstellensatz: a proper ideal J of a finitely generated algebra A over an
algebraically closed field k lies in the kernel of some k-algebra homomorphism A → k. -/
theorem Ideal.exists_le_ker_of_finiteType {k A} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [f : Algebra.FiniteType k A] {J} (n : J ≠ ⊤)
    : ∃ o : A →ₐ[k] k, J ≤ RingHom.ker o := have ⟨m, _, j⟩ := J.exists_le_maximal n
  have := @finite_of_finite_type_of_isJacobsonRing k _ _ (Quotient.field m) _ _ _
  ⟨IsAlgClosed.lift.comp (Quotient.mkₐ k m), (by simp [Quotient.eq_zero_iff_mem.2, @j · ·])⟩

end
