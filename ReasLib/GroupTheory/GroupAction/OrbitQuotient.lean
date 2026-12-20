/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/GroupTheory/GroupAction/Defs.lean
-/

module

public import Mathlib.GroupTheory.GroupAction.Defs

/-! # Group actions -/

@[expose] public section

/-- Multiplication descends to orbits when the scalar action satisfies
`g • (x * y) = (g • x) * y`. Commutativity gives compatibility in the second argument. -/
instance MulAction.orbitRel.instCommMonoidQuotient (G M : Type*) [Group G] [CommMonoid M] [MulAction G M]
    [IsScalarTower G M M] : CommMonoid (MulAction.orbitRel.Quotient G M) where
  mul x y := Quotient.liftOn₂' x y (.mk _ <| · * ·) <| by
    rintro _ _ x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact Quotient.sound ⟨a * b, by simp [smul_mul_assoc, mul_comm x, smul_smul]⟩
  mul_assoc x y z := Quotient.inductionOn₃' x y z fun _ _ _ ↦
    show Quotient.mk'' _ = Quotient.mk'' _ by rw [mul_assoc]
  one := Quotient.mk'' 1
  one_mul x := Quotient.inductionOn' x fun _ ↦ show Quotient.mk'' _ = Quotient.mk'' _ by simp
  mul_one x := Quotient.inductionOn' x fun _ ↦ show Quotient.mk'' _ = Quotient.mk'' _ by simp
  mul_comm x y := Quotient.inductionOn₂' x y fun _ _ ↦
    show Quotient.mk'' _ = Quotient.mk'' _ by rw [mul_comm]
