/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.AdicCompletion
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.PolynomialPoincare
public import ReasLib.RingTheory.Kaehler.DeRham.Connection
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.BaseChange

@[expose] public section

open CategoryTheory
open DPPolynomial.DeRham
open scoped TensorProduct

universe u

namespace DPPolynomial.DeRham

/-- The principal ideal `(p)` of `B` used for p-adic completion. -/
noncomputable abbrev principalIdealB (B : Type u) [CommRing B] (p : ℕ) : Ideal B :=
  AdicCompletion.principalIdeal B p

/-- The principal ideal `(p)` of `P` used for p-adic completion. -/
noncomputable abbrev principalIdealP (B : Type u) [CommRing B] (ι : Type u) (p : ℕ) :
    Ideal (DPPolynomial B ι) :=
  AdicCompletion.principalIdeal (DPPolynomial B ι) p

/-- The p-adic completion `D` of `B`. -/
noncomputable abbrev completedRingB (B : Type u) [CommRing B] (p : ℕ) : Type u :=
  AdicCompletion (principalIdealB B p) B

/-- The p-adic completion `D'` of `P`. -/
noncomputable abbrev completedRingP (B : Type u) [CommRing B] (ι : Type u) (p : ℕ) : Type u :=
  AdicCompletion (principalIdealP B ι p) (DPPolynomial B ι)

/-- Completed tensor `M ⊗^∧[B] N` as the p-adic completion of `M ⊗[B] N`. -/
noncomputable abbrev completedTensorB (B : Type u) [CommRing B] (p : ℕ) (M N : Type u)
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] : Type u :=
  AdicCompletion (principalIdealB B p) (M ⊗[B] N)

/-- Completed tensor is the p-adic completion of the ordinary tensor product over `B`. -/
theorem completedTensorB_spec (B : Type u) [CommRing B] (p : ℕ) (M N : Type u)
    [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] :
    completedTensorB B p M N = AdicCompletion (principalIdealB B p) (M ⊗[B] N) := rfl

section CompletedForms

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (ι : Type u) (p : ℕ)

end CompletedForms

end DPPolynomial.DeRham

namespace Connection

universe v

section AlgebraicCompletion

variable {A B Ω M : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable [AddCommGroup M] [Module B M]
variable {D : Derivation A B Ω} {family : DifferentialOperator.DeRham.Family A B Ω}

/-- Degreewise principal-adic completion of the terms of an algebraic connection. -/
noncomputable def completedDeRhamTerm (conn : Connection D M) (p : ℕ) : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of (AdicCompletion (AdicCompletion.principalIdeal B p) M)
  | degree + 1 => AddCommGrpCat.of
      (AdicCompletion (AdicCompletion.principalIdeal B p)
        (M ⊗[B] exteriorPower.form B Ω (degree + 1)))

end AlgebraicCompletion

namespace Adic

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (p : ℕ)
variable {M : Type u} [AddCommGroup M] [Module (completedRingB B p) M]

private theorem completedMap_add_apply
    {R U V : Type u} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (I : Ideal R) (first second : U →ₗ[R] V)
    (element : AdicCompletion I U) :
    AdicCompletion.map I (first + second) element =
      AdicCompletion.map I first element + AdicCompletion.map I second element := by
  apply AdicCompletion.ext
  intro degree
  simp only [AdicCompletion.map_val_apply, AdicCompletion.val_add_apply]
  refine Quotient.inductionOn (element.val degree) ?_
  intro representative
  rfl

private theorem completedMap_smul_apply
    {R U V : Type u} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (I : Ideal R) (r : R) (map : U →ₗ[R] V)
    (element : AdicCompletion I U) :
    AdicCompletion.map I (r • map) element = r • AdicCompletion.map I map element := by
  apply AdicCompletion.ext
  intro degree
  simp only [AdicCompletion.map_val_apply, AdicCompletion.val_smul_apply]
  refine Quotient.inductionOn (element.val degree) ?_
  intro representative
  rfl

private theorem completionPairing_balanced
    (R : Type u) [CommRing R] (I : Ideal R)
    {M E F G : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]
    (deriv : R →+ E) (diff : F →+ G) (wedge : E →ₗ[R] F →ₗ[R] G)
    (conn : M →+ AdicCompletion I (M ⊗[R] E))
    (hleibniz : ∀ (r : R) (m : M), conn (r • m) = r • conn m +
      AdicCompletion.of I _ (m ⊗ₜ[R] deriv r))
    (hdiff : ∀ (r : R) (x : F), diff (r • x) = wedge (deriv r) x + r • diff x)
    (r : R) (m : M) (form : F) :
    AdicCompletion.map I (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (wedge.flip form))
        (conn (r • m)) + AdicCompletion.of I _ ((r • m) ⊗ₜ[R] diff form) =
      AdicCompletion.map I (TensorProduct.map (LinearMap.id : M →ₗ[R] M)
        (wedge.flip (r • form))) (conn m) +
        AdicCompletion.of I _ (m ⊗ₜ[R] diff (r • form)) := by
  rw [hleibniz, map_add, LinearMap.map_smul_of_tower, AdicCompletion.map_of,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.flip_apply, hdiff,
    map_smul wedge.flip, TensorProduct.map_smul_right, completedMap_smul_apply,
    TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul,
    map_add, map_smul]
  simp only [TensorProduct.tmul_smul, map_smul]
  abel

variable (M) in
/-- The completed source complex has the original complete module in degree zero. -/
noncomputable def term : ℕ → AddCommGrpCat
  | 0 => AddCommGrpCat.of M
  | degree + 1 => AddCommGrpCat.of
      (completedTensorB (completedRingB B p) p M (exteriorPower.completedForm B p (formB A B δ) (degree + 1)))

/-- Degree zero of the completed source terms is the given module itself. -/
theorem term_zero : term A B δ p M 0 = AddCommGrpCat.of M := rfl

end Adic

end Connection

end
