/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Inseparable
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic
public import ReasLib.RingTheory.Localization.AtPrime.Int
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Differential forms on a completed inseparable extension

The relative Kähler one-forms on the completed extension are quotiented by the
divided-power differentiation relations for the base ideal and the new coordinate.
The universal derivation followed by this quotient gives the derivation with values
in divided-power one-forms.

Positive-degree forms are the adic completions of the exterior powers of these
one-forms. Degree zero is the completed extension ring itself. The terms with
coefficients are completed tensor products of the coefficient module with these forms.
-/

public section

open CategoryTheory
open DPPolynomial.DeRham
open exteriorPower.form
open scoped TensorProduct

universe u

namespace Connection.Adic

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (p : ℕ)
variable (lam : completedRingB B p)

/-- The divided-power differentiation relations transported from the base ring, together
with the differentiation relations of the formal divided powers of the new coordinate. -/
noncomputable def inseparableRelations :
    Submodule (DividedPowers.Inseparable.completion p lam)
      Ω[DividedPowers.Inseparable.completion p lam ⁄ A] :=
  Submodule.span _
    ({ω | ∃ (n : ℕ) (x : B), x ∈ J ∧ 1 ≤ n ∧
      ω = KaehlerDifferential.D A (DividedPowers.Inseparable.completion p lam) (algebraMap B (DividedPowers.Inseparable.completion p lam) (δ.dpow n x)) -
        algebraMap B (DividedPowers.Inseparable.completion p lam) (δ.dpow (n - 1) x) •
          KaehlerDifferential.D A (DividedPowers.Inseparable.completion p lam) (algebraMap B (DividedPowers.Inseparable.completion p lam) x)} ∪
    {ω | ∃ n : ℕ,
      ω = KaehlerDifferential.D A (DividedPowers.Inseparable.completion p lam) (DividedPowers.Inseparable.xiPow p lam (n + 1)) -
        DividedPowers.Inseparable.xiPow p lam n •
          KaehlerDifferential.D A (DividedPowers.Inseparable.completion p lam) (DividedPowers.Inseparable.xiPow p lam 1)})

/-- One-forms on the completed inseparable extension modulo divided-power differentiation. -/
noncomputable def inseparableOneForm : Type u :=
  Ω[DividedPowers.Inseparable.completion p lam ⁄ A] ⧸
    inseparableRelations A B δ p lam

/-- The quotient of Kähler one-forms carries its canonical additive group. -/
noncomputable instance inseparableOneFormAddCommGroup :
    AddCommGroup (inseparableOneForm A B δ p lam) :=
  inferInstanceAs (AddCommGroup (Ω[DividedPowers.Inseparable.completion p lam ⁄ A] ⧸
    inseparableRelations A B δ p lam))

/-- The extension ring acts on its quotient module of one-forms. -/
noncomputable instance inseparableOneFormExtensionModule :
    Module (DividedPowers.Inseparable.completion p lam)
      (inseparableOneForm A B δ p lam) :=
  inferInstanceAs (Module (DividedPowers.Inseparable.completion p lam)
    (Ω[DividedPowers.Inseparable.completion p lam ⁄ A] ⧸
      inseparableRelations A B δ p lam))

/-- Base coefficients act on the quotient one-forms through the canonical coefficient map. -/
noncomputable instance inseparableOneFormModule :
    Module B (inseparableOneForm A B δ p lam) :=
  Module.compHom _ (algebraMap B (DividedPowers.Inseparable.completion p lam))

/-- The base and extension scalar actions on quotient one-forms are compatible. -/
instance inseparableOneFormTower :
    IsScalarTower B (DividedPowers.Inseparable.completion p lam)
      (inseparableOneForm A B δ p lam) :=
  IsScalarTower.of_compHom B (DividedPowers.Inseparable.completion p lam)
    (inseparableOneForm A B δ p lam)

/-- The ground ring acts on the quotient one-forms through the extension ring. -/
noncomputable instance inseparableOneFormGroundModule :
    Module A (inseparableOneForm A B δ p lam) :=
  Module.compHom _ (algebraMap A (DividedPowers.Inseparable.completion p lam))

/-- Ground-ring scalars are compatible with extension scalars on quotient one-forms. -/
instance inseparableOneFormGroundTower :
    IsScalarTower A (DividedPowers.Inseparable.completion p lam)
      (inseparableOneForm A B δ p lam) :=
  IsScalarTower.of_compHom A (DividedPowers.Inseparable.completion p lam)
    (inseparableOneForm A B δ p lam)

/-- The ground-ring and base-ring scalar actions agree on the completed extension. -/
instance inseparableBaseTower :
    IsScalarTower A B (DividedPowers.Inseparable.completion p lam) :=
  ⟨fun a b r ↦ by
    ext n
    exact smul_assoc a b (r.val n)⟩

/-- Restriction to the base ring preserves the ground-ring action on quotient one-forms. -/
instance inseparableOneFormBaseTower :
    IsScalarTower A B (inseparableOneForm A B δ p lam) :=
  ⟨fun a b w ↦ by
    change (algebraMap B (DividedPowers.Inseparable.completion p lam) (a • b)) • w = _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B
      (DividedPowers.Inseparable.completion p lam)]
    exact mul_smul _ _ _⟩

/-- The quotient of the universal Kähler derivation by the divided-power relations. -/
noncomputable def inseparableDerivation :
    Derivation A (DividedPowers.Inseparable.completion p lam)
      (inseparableOneForm A B δ p lam) :=
  (show Ω[DividedPowers.Inseparable.completion p lam ⁄ A] →ₗ[DividedPowers.Inseparable.completion p lam]
    inseparableOneForm A B δ p lam from
      (inseparableRelations A B δ p lam).mkQ).compDer
        (KaehlerDifferential.D A (DividedPowers.Inseparable.completion p lam))

/-- The Kähler coefficient map followed by the quotient by the target relations. -/
private noncomputable def inseparableKaehlerMap :
    Ω[B⁄A] →ₗ[B] inseparableOneForm A B δ p lam :=
  Derivation.liftKaehlerDifferential
    ((inseparableDerivation A B δ p lam).compAlgebraMap B)

/-- Target forms have the completed extension ring in degree zero and completed exterior
powers of the quotient one-forms in positive degrees. -/
@[expose]
noncomputable def inseparableForm : ℕ → Type u
  | 0 => DividedPowers.Inseparable.completion p lam
  | degree + 1 => AdicCompletion (principalIdealB B p)
      (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) (degree + 1))

/-- Each target form degree is an additive commutative group. -/
noncomputable instance inseparableFormAddCommGroup (degree : ℕ) :
    AddCommGroup (inseparableForm A B δ p lam degree) :=
  match degree with
  | 0 => inferInstanceAs (AddCommGroup (DividedPowers.Inseparable.completion p lam))
  | degree + 1 => inferInstanceAs (AddCommGroup (AdicCompletion (principalIdealB B p)
      (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) (degree + 1))))

/-- The completed base ring acts canonically on every degree of the target forms. -/
noncomputable instance inseparableFormModule (degree : ℕ) :
    Module (completedRingB B p) (inseparableForm A B δ p lam degree) :=
  match degree with
  | 0 => inferInstanceAs (Module (completedRingB B p)
      (DividedPowers.Inseparable.completion p lam))
  | degree + 1 => inferInstanceAs (Module (completedRingB B p)
      (AdicCompletion (principalIdealB B p)
        (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
          (inseparableOneForm A B δ p lam) (degree + 1))))

/-- Exterior powers of quotient one-forms have the native extension-ring action. -/
noncomputable instance inseparableAlgebraicFormExtensionModule (degree : ℕ) :
    Module (DividedPowers.Inseparable.completion p lam)
      (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) degree) :=
  exteriorPower.form.module degree

/-- Base scalars act on the target exterior powers through the coefficient extension. -/
noncomputable instance inseparableAlgebraicFormBaseModule (degree : ℕ) :
    Module B (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
      (inseparableOneForm A B δ p lam) degree) :=
  exteriorPower.form.moduleOfScalarTower degree

/-- The two extension-ring actions on its exterior forms commute. -/
instance inseparableAlgebraicFormSMulComm (degree : ℕ) :
    SMulCommClass (DividedPowers.Inseparable.completion p lam)
      (DividedPowers.Inseparable.completion p lam)
      (exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) degree) :=
  ⟨fun r s form ↦ by rw [smul_smul, smul_smul, mul_comm]⟩

/-- Evaluation of formal additive basic forms in the target exterior powers. -/
private noncomputable def inseparableBasicEvaluation (degree : ℕ) :
    ((DividedPowers.Inseparable.completion p lam ×
      (Fin degree → DividedPowers.Inseparable.completion p lam)) →₀ ℤ) →+
      exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) degree :=
  (Finsupp.linearCombination ℤ (fun entries : DividedPowers.Inseparable.completion p lam ×
      (Fin degree → DividedPowers.Inseparable.completion p lam) ↦
    DifferentialOperator.DeRham.basicForm (inseparableDerivation A B δ p lam)
      degree entries.1 entries.2)).toAddMonoidHom

/-- Differentiation of a basic form differentiates its coefficient and prepends that differential. -/
private noncomputable def inseparableBasicDifferential (degree : ℕ) :
    ((DividedPowers.Inseparable.completion p lam ×
      (Fin degree → DividedPowers.Inseparable.completion p lam)) →₀ ℤ) →+
      exteriorPower.form (DividedPowers.Inseparable.completion p lam)
        (inseparableOneForm A B δ p lam) (degree + 1) :=
  (Finsupp.linearCombination ℤ (fun entries : DividedPowers.Inseparable.completion p lam ×
      (Fin degree → DividedPowers.Inseparable.completion p lam) ↦
    DifferentialOperator.DeRham.exactForm (inseparableDerivation A B δ p lam)
      (degree + 1) (Fin.cons entries.1 entries.2))).toAddMonoidHom

/-- A total representative of a form in the additive presentation by basic forms. -/
private noncomputable def inseparableBasicRepresentative (degree : ℕ) :=
  Function.invFun (inseparableBasicEvaluation A B δ p lam degree)

/-- The divided-power ideal on the inseparable extension is generated by the base ideal
and all positive formal divided powers of the new coordinate. -/
noncomputable def inseparableIdeal : Ideal (DividedPowers.Inseparable.completion p lam) :=
  Ideal.span ((algebraMap B (DividedPowers.Inseparable.completion p lam)) '' (J : Set B) ∪
    Set.range (fun n : ℕ ↦ DividedPowers.Inseparable.xiPow p lam (n + 1)))

variable {M : Type u} [AddCommGroup M] [Module (completedRingB B p) M]

variable (M) in
/-- Each target degree is the completed tensor product of coefficients with target forms,
including completed coefficient extension in degree zero. -/
@[expose]
noncomputable def inseparableTerm (degree : ℕ) : AddCommGrpCat :=
  AddCommGrpCat.of
    (completedTensorB (completedRingB B p) p M (inseparableForm A B δ p lam degree))

end Connection.Adic
