/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Category/ModuleCat/Dualizable.lean
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Exact pairings of modules

An exact pairing of modules over a commutative ring makes both modules finite projective and
identifies either chosen dual with the corresponding linear dual.  Over a field, the associated
bilinear form is finite-dimensional and nondegenerate.  The API takes the exact pairing explicitly,
so consumers do not need to alter the local instance environment.

@stack 0FNJ
-/

@[expose] public section

universe u

namespace CategoryTheory.ExactPairing

open CategoryTheory.MonoidalCategory
open scoped TensorProduct

section CommRing

variable {R : Type u} [CommRing R]
variable {M N : ModuleCat R}

/-- The closed-monoidal dual of a module is its ordinary linear dual. -/
@[stacks 0FNJ "closed-monoidal dual of a module"]
noncomputable def closedDualIso (M : ModuleCat R) :
    MonoidalClosed.dual M ≅ ModuleCat.of R (Module.Dual R M) :=
  (ModuleCat.homLinearEquiv :
    (M ⟶ 𝟙_ (ModuleCat R)) ≃ₗ[R] Module.Dual R M).toModuleIso

/-- Applying a functional to the first tensor factor of a raw coevaluation element. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromCoevaluationFn (η : 𝟙_ (ModuleCat R) ⟶ M ⊗ N) (φ : Module.Dual R M) : N :=
  (TensorProduct.lid R N)
    ((TensorProduct.map φ (LinearMap.id : N →ₗ[R] N))
      (η (1 : R)))

/-- Applying a functional to the first tensor factor of an exact-pairing coevaluation. -/
@[stacks 0FNJ "module dual comparison on elements"]
def fromModuleDualFn (p : ExactPairing M N) (phi : Module.Dual R M) : N :=
  fromCoevaluationFn p.coevaluation' phi

/-- A raw evaluation determines a morphism from `N` to `Module.Dual R M`. -/
@[stacks 0FNJ "module morphism induced by evaluation"]
noncomputable def toModuleDualOfEvaluation (ε : N ⊗ M ⟶ 𝟙_ (ModuleCat R)) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  MonoidalClosed.curry ((β_ M N).hom ≫ ε) ≫ (closedDualIso M).hom

/-- The inverse comparison from a chosen left dual `N` to the linear dual of `M`. -/
@[stacks 0FNJ "inverse module dual comparison"]
noncomputable def toModuleDual (p : ExactPairing M N) :
    N ⟶ ModuleCat.of R (Module.Dual R M) :=
  toModuleDualOfEvaluation p.evaluation'

end CommRing

variable {F : Type u} [Field F]
variable {M N : ModuleCat F}

/-- The curried linear evaluation associated to an explicit exact pairing of modules. -/
@[stacks 0FNJ "curried evaluation over a field"]
def evaluationLinear (p : ExactPairing M N) : N →ₗ[F] M →ₗ[F] F :=
  TensorProduct.curry p.evaluation'.hom

end CategoryTheory.ExactPairing

namespace ModuleCat

open CategoryTheory Category MonoidalCategory
open scoped TensorProduct

universe uF

section CommRing

variable {R : Type uF} [CommRing R] (X Y : ModuleCat.{uF} R) [pair : ExactPairing X Y]

/-- Expansion of the identity of `X` coming from the `X`-triangle. -/
lemma sum_evaluation_smul_left (s : Finset (X × Y)) (hs : ((η_ X Y).hom (1 : R)) = ∑ x ∈ s, x.1 ⊗ₜ[R] x.2)
    (v : X) : ∑ x ∈ s, ((ε_ X Y).hom (x.2 ⊗ₜ[R] v)) • x.1 = v := by
  simpa [-ExactPairing.evaluation_coevaluation, hs, TensorProduct.sum_tmul,
    MonoidalCategory.whiskerLeft_apply X (ε_ X Y)] using congrArg (TensorProduct.rid R X)
    congr($(ExactPairing.evaluation_coevaluation X Y).hom ((1 : R) ⊗ₜ[R] v))

/-- Expansion of the identity of `Y` coming from the `Y`-triangle. -/
lemma sum_evaluation_smul_right (s : Finset (X × Y)) (hs : ((η_ X Y).hom (1 : R)) = ∑ x ∈ s, x.1 ⊗ₜ[R] x.2)
    (y : Y) : ∑ x ∈ s, ((ε_ X Y).hom (y ⊗ₜ[R] x.1)) • x.2 = y := by
  simpa [-ExactPairing.coevaluation_evaluation, hs, TensorProduct.tmul_sum,
    MonoidalCategory.whiskerRight_apply (ε_ X Y) Y] using congrArg (TensorProduct.lid R Y)
    congr($(ExactPairing.coevaluation_evaluation X Y).hom (y ⊗ₜ[R] (1 : R)))

include pair in
/-- A dualizable module is finitely generated. -/
theorem finite_of_exactPairing : Module.Finite R X := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((η_ X Y).hom (1 : R))
  refine Module.Finite.of_one_mem_range_dualTensorHom (R := R) (M := X) ⟨
    ∑ x ∈ s, ((ε_ X Y).hom ∘ₗ TensorProduct.mk R Y X x.2) ⊗ₜ[R] x.1, ?_⟩
  ext v
  rw [map_sum, LinearMap.sum_apply, show (1 : X →ₗ[R] X) v = v from rfl]
  exact .trans (Finset.sum_congr rfl fun _ _ => rfl) (sum_evaluation_smul_left X Y s hs v)

end CommRing

section Field

variable {F : Type uF} [Field F] (X Y : ModuleCat.{uF} F) [p : ExactPairing X Y]

lemma evaluationLinear_apply (y : Y) (x : X) : p.evaluationLinear y x = (ε_ X Y).hom (y ⊗ₜ[F] x) := rfl

/-- The evaluation of an exact pairing of `F`-modules is perfect. -/
theorem isPerfPair_evaluationLinear : (p.evaluationLinear).IsPerfPair := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((η_ X Y).hom (1 : F))
  have : FiniteDimensional F X := finite_of_exactPairing X Y
  refine LinearMap.IsPerfPair.of_injective' ?_ ?_ <;>
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  · rw [← sum_evaluation_smul_right X Y s hs v]
    exact Finset.sum_eq_zero fun x _ => by simp [← evaluationLinear_apply, hv]
  · rw [← sum_evaluation_smul_left X Y s hs v]
    exact Finset.sum_eq_zero fun z _ => by simp [← evaluationLinear_apply, ← LinearMap.flip_apply, hv]

end Field

end ModuleCat
