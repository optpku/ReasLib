/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.DividedPowers.TrivSqZeroExt
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The closed fibre of a divided power square-zero extension

Let `J` be an ideal of a commutative `A`-algebra `B` with divided powers.
The left and right actions of `B` agree on the module of relative divided power
one-forms, which serves as the square-zero summand of the trivial extension of
`B`. Projection from this extension onto `B ⧸ J` is surjective. Its kernel
consists of pairs whose first coordinate belongs to `J`, with any one-form
as the second coordinate. Quotienting by this divided power ideal therefore
recovers the closed fibre `B ⧸ J`.
-/

@[expose] public section
open KaehlerDifferential.DeRham
universe u
namespace CrystallinePDDeRham
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)

/-- Right scalar multiplication on PD forms is the same actual scalar
action as the left action, since the coefficient ring is commutative. -/
noncomputable instance oneFormsOppositeModule : Module Bᵐᵒᵖ (ambientDividedPowerDifferential (A := A) δ) :=
  Module.compHom (ambientDividedPowerDifferential (A := A) δ)
    ((RingHom.id B).fromOpposite (fun x y ↦ Commute.all x y))

/-- The opposite action used by the PD square-zero extension is central. -/
instance oneFormsCentralScalar : IsCentralScalar B (ambientDividedPowerDifferential (A := A) δ) where
  op_smul_eq_smul _ _ := rfl

section SquareZero
variable [Module Bᵐᵒᵖ (ambientDividedPowerDifferential (A := A) δ)]
variable [IsCentralScalar B (ambientDividedPowerDifferential (A := A) δ)]

/-- Projection of the PD square-zero extension onto the original closed fibre. -/
noncomputable def closedFibreMap : TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) δ) →+* B ⧸ J :=
  (Ideal.Quotient.mk J).comp (TrivSqZeroExt.fstHom B B (ambientDividedPowerDifferential (A := A) δ)).toRingHom

/-- Every closed-fibre element lifts through the first-coordinate inclusion. -/
theorem closedFibreMap_surjective : Function.Surjective (closedFibreMap A B δ) := by
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨TrivSqZeroExt.inl b, rfl⟩

/-- The kernel of projection to the closed fibre is exactly the DP ideal,
including the whole square-zero differential factor. -/
theorem closedFibreMap_kernel :
    RingHom.ker (closedFibreMap A B δ) = DividedPowers.TrivSqZeroExt.ideal (ambientDividedPowerDifferential (A := A) δ) J := by
  ext x
  change Ideal.Quotient.mk J x.fst = 0 ↔ x.fst ∈ J
  exact Ideal.Quotient.eq_zero_iff_mem

/-- The square-zero PD thickening has the same closed fibre, through its
actual quotient map. No arbitrary scheme or ring identification is chosen. -/
noncomputable def closedFibreEquiv :
    TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) δ) ⧸
        DividedPowers.TrivSqZeroExt.ideal (ambientDividedPowerDifferential (A := A) δ) J ≃+* B ⧸ J :=
  (Ideal.quotEquivOfEq (closedFibreMap_kernel A B δ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := closedFibreMap A B δ)
      (closedFibreMap_surjective A B δ))

end SquareZero

end CrystallinePDDeRham
