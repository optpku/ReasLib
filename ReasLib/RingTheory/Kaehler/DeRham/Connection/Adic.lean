/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.LinearAlgebra.ExteriorPower.AdicCompletion
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers
public import ReasLib.RingTheory.DividedPowers.DeRham.Completion
public import ReasLib.RingTheory.Kaehler.DeRham.Connection
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.BaseChange

/-!
# Adic completion of connection terms

The completed tensor product uses the same principal ideal for the base
ring and the modules of forms.

For an algebraic connection, `Connection.completedDeRhamTerm` completes the coefficient
module in degree zero and the tensor products with exterior powers in positive degrees.
For a module over the completed coefficient ring, `Connection.Adic.term` uses the module
itself in degree zero and takes completed tensor products with completed forms in
positive degrees.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

open DPPolynomial.DeRham KaehlerDifferential.DeRham

namespace Connection

section AlgebraicCompletion

variable {A B Ω M : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable [AddCommGroup M] [Module B M]
variable {D : Derivation A B Ω}

/-- Degreewise principal-adic completion of the terms of an algebraic connection. -/
noncomputable def completedDeRhamTerm (_conn : Connection D M) (p : ℕ) : ℕ → AddCommGrpCat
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
      (completedTensor (completedRingB B p) p M
        (exteriorPower.completedForm B p (ambientDividedPowerDifferential (A := A) δ) (degree + 1)))

/-- Degree zero of the completed source terms is the given module itself. -/
theorem term_zero : term A B δ p M 0 = AddCommGrpCat.of M := rfl

end Adic

end Connection

end
