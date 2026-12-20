/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/FiniteStability.lean
-/

module

public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
import ReasLib.Tactic.StacksAttribute

/-! # Finiteness and finite presentation after tensor base change
-/

@[expose] public section

open scoped TensorProduct

variable {R S M R' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
  [CommRing R'] [Algebra R R']

/-- Interchange the two tensor factors and cancel the base change of the ring. -/
noncomputable def Module.tensorBaseChangeEquiv :
    ((S ⊗[R] R') ⊗[S] M) ≃ₗ[S] (M ⊗[R] R') :=
  (TensorProduct.comm S _ M).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M R')

@[simp]
theorem Module.tensorBaseChangeEquiv_tmul (s : S) (r : R') (m : M) :
    Module.tensorBaseChangeEquiv ((s ⊗ₜ[R] r) ⊗ₜ[S] m) = (s • m) ⊗ₜ[R] r := by
  simp [Module.tensorBaseChangeEquiv]

open scoped TensorProduct.Right

/-! The action of the tensor product is induced by the two commuting actions.
Use `open scoped TensorProduct.Algebra` to select it. Its priority lets
`TensorProduct.leftModule` handle the base change on the left of the equivalence. -/
scoped[TensorProduct.Algebra] attribute [instance 100] TensorProduct.Algebra.module

open scoped TensorProduct.Algebra

theorem Module.tensorBaseChangeEquiv_smul (c : S ⊗[R] R') (x : (S ⊗[R] R') ⊗[S] M) :
    Module.tensorBaseChangeEquiv (c • x) = c • Module.tensorBaseChangeEquiv x := by
  induction c with
  | tmul s r =>
    induction x with
    | tmul c' m =>
      induction c' with
      | tmul s' r' =>
        simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.Algebra.smul_def,
          TensorProduct.smul_tmul', mul_smul]
      | add u v hu hv => simp [TensorProduct.add_tmul, hu, hv]
    | add u v hu hv => simp [hu, hv]
  | add u v hu hv => simp [add_smul, hu, hv]

/-- The base change equivalence is linear over the base-changed ring. -/
noncomputable def Module.tensorBaseChangeEquivLinear :
    ((S ⊗[R] R') ⊗[S] M) ≃ₗ[S ⊗[R] R'] (M ⊗[R] R') :=
  { Module.tensorBaseChangeEquiv with
    map_smul' := Module.tensorBaseChangeEquiv_smul }

/-- **Stacks 05G5 (1)**: if `M` is a finite `S`-module then `M' = M ⊗[R] R'` is a finite
`S' = S ⊗[R] R'`-module. -/
@[stacks 05G5 "(1)"]
theorem Module.Finite.tensorBaseChange [Module.Finite S M] :
    Module.Finite (S ⊗[R] R') (M ⊗[R] R') :=
  have : Module.Finite (S ⊗[R] R') ((S ⊗[R] R') ⊗[S] M) :=
    Module.Finite.base_change S (S ⊗[R] R') M
  Module.Finite.equiv Module.tensorBaseChangeEquivLinear

/-- **Stacks 05G5 (2)**: if `M` is a finitely presented `S`-module then `M' = M ⊗[R] R'` is a
finitely presented `S' = S ⊗[R] R'`-module. -/
@[stacks 05G5 "(2)"]
theorem Module.FinitePresentation.tensorBaseChange [Module.FinitePresentation S M] :
    Module.FinitePresentation (S ⊗[R] R') (M ⊗[R] R') :=
  have : Module.FinitePresentation (S ⊗[R] R') ((S ⊗[R] R') ⊗[S] M) :=
    instFinitePresentationTensorProduct
  Module.FinitePresentation.of_equiv Module.tensorBaseChangeEquivLinear

add_to_stacks 05G5 "(3): if `R → S` is of finite type then so is the base change `R' → S'`."
  Algebra.FiniteType.baseChange
add_to_stacks 05G5 "(4): if `R → S` is of finite presentation then so is the base change
  `R' → S'`." Algebra.FinitePresentation.baseChange
