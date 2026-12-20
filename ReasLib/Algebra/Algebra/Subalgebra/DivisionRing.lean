/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Algebra/Subalgebra/DivisionRing.lean
-/

module

public import Mathlib.FieldTheory.JacobsonNoether
import ReasLib.FieldTheory.Separable.Basic

/-! # Subalgebras of integral division algebras -/

@[expose] public section

open scoped IsMulCommutative Subalgebra

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

/-- Every nonzero element of a subalgebra of a division algebra integral over the base is a unit
of the subalgebra, its inverse being the ambient one. -/
theorem Subalgebra.isUnit_or_eq_zero_of_isIntegral [Algebra.IsIntegral k D] (L : Subalgebra k D)
    (x : ↥L) : IsUnit x ∨ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inr rfl
  · exact Or.inl ⟨⟨x, ⟨(x : D)⁻¹, (Algebra.IsIntegral.isIntegral (R := k) (x : D)).inv_mem x.2⟩,
      Subtype.ext (mul_inv_cancel₀ fun h ↦ hx (Subtype.ext h)),
      Subtype.ext (inv_mul_cancel₀ fun h ↦ hx (Subtype.ext h))⟩, rfl⟩

/-- A subalgebra of a division algebra integral over the base is a division ring. Built over the
canonical `Ring` instance, so no instance diamonds arise. -/
noncomputable abbrev Subalgebra.divisionRingOfIsIntegral [Algebra.IsIntegral k D]
    (L : Subalgebra k D) : DivisionRing ↥L :=
  DivisionRing.ofIsUnitOrEqZero L.isUnit_or_eq_zero_of_isIntegral

/-- A commutative subalgebra of a division algebra integral over the base is a field. Built over
the canonical `CommRing` instance, so no instance diamonds arise. -/
noncomputable abbrev Subalgebra.fieldOfIsIntegral [Algebra.IsIntegral k D]
    (L : Subalgebra k D) [IsMulCommutative L] : Field ↥L :=
  Field.ofIsUnitOrEqZero L.isUnit_or_eq_zero_of_isIntegral

/-! ### Directed suprema of separable subalgebras -/

/-- A directed supremum of separable subalgebras is separable: every element of the
supremum already lies in one of the subalgebras. -/
theorem Subalgebra.isSeparable_iSup_of_directed {A ι : Type*} [Ring A] [Algebra k A]
    {K : ι → Subalgebra k A} (dir : Directed (· ≤ ·) K)
    [hK : ∀ i, Algebra.IsSeparable k (K i)] :
    Algebra.IsSeparable k (⨆ i, K i : Subalgebra k A) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [iSup_of_empty, Subalgebra.isSeparable_iff]
    intro x hx
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hx
    exact isSeparable_algebraMap c
  rw [Subalgebra.isSeparable_iff]
  intro x hx
  rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed dir] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  exact Subalgebra.isSeparable_iff.1 (hK i) x hi
