/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Depth.Ext
public import ReasLib.RingTheory.Depth.Equiv
public import ReasLib.RingTheory.Flatness.LocalCriterion
public import stacks_project.Chap10.Lemma_10_99_4
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Regular
public import ReasLib.LinearAlgebra.QuotientByIdeal.Mapped
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

open RingTheory Sequence Ideal IsLocalRing
open Ideal.Quotient.Map
open TensorProduct.AlgebraTensorModule
open scoped TensorProduct Pointwise Ideal.Fiber.Quotient Algebra.TensorProduct.Right

universe u v w x uA uP

section

variable {R : Type u} {S : Type v} {M : Type w} {N : Type x}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
variable [IsNoetherianRing R] [IsNoetherianRing S]
variable [AddCommGroup M] [Module R M] [Module.Finite R M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
variable [Module.Finite S N] [Module.Flat R N]

local notation "𝔪S" => Ideal.map (algebraMap R S) (maximalIdeal R)
local notation "ClosedFiber" => Ideal.Fiber (maximalIdeal R) S
local notation "ClosedFiberModule" => ClosedFiber ⊗[S] N

/- Domain-style sampling pass:
* primary domain: local commutative algebra of depth for finite modules under flat local base
  change, with the closed fiber carried by the canonical fiber-ring owner;
* sampled owner declarations:
  `moduleDepth`,
  `Ideal.Fiber`,
  `Module.Finite.base_change`,
  `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`;
* best owner abstraction: the right-hand side belongs on the canonical local depth
  `moduleDepth ClosedFiber ClosedFiberModule`, where
  `ClosedFiber = Ideal.Fiber (maximalIdeal R) S` and
  `ClosedFiberModule = ClosedFiber ⊗[S] N`; the quotient module
  `N ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S N))` is only a bridge.

Primitive data vs. derived API:
* primitive data: the local flat map `R → S`, the finite `R`-module `M`, and the finite
  `S`-module `N` that is flat over `R`;
* derived API: the quotient presentation of the closed fiber and of the closed-fiber module.

Source/core/bridge triage:
* `source-facing`: the Stacks additivity formula for depth under flat local base change;
* `core/canonical`: `moduleDepth` on the owner ring/module pair `ClosedFiber` and
  `ClosedFiberModule`;
* `bridge/view`: the quotient presentation `S ⧸ 𝔪S` and
  `N ⧸ (𝔪S • (⊤ : Submodule S N))`.
-/

/-- The tensor product `N ⊗[R] M`, which represents `M ⊗[R] N` in a form carrying its natural
`S`-module structure, is finite over `S` under the flat local algebra hypotheses. -/
instance : Module.Finite S (N ⊗[R] M) := by
  -- Proof comment: first base change the finite `R`-module `M` to `S`, then tensor over `S`
  -- with the finite `S`-module `N`, and finally transport finiteness back through the standard
  -- base-change comparison.
  let _ : Module.Finite S (S ⊗[R] M) := by infer_instance
  let _ : Module.Finite S ((S ⊗[R] M) ⊗[S] N) := by infer_instance
  let e :
      ((S ⊗[R] M) ⊗[S] N) ≃ₗ[S] (N ⊗[R] M) :=
    (TensorProduct.comm S (S ⊗[R] M) N).trans <|
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S S N M
  simpa using (Module.Finite.equiv e : Module.Finite S (N ⊗[R] M))

/-- Helper for Lemma 10.163.1: an element killed by the maximal ideal defines the canonical
residue-field line inside the module. -/
noncomputable def residueField_to_module_map_of_annihilated
    {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Type*} [AddCommGroup P] [Module A P]
    (p : P) (hpann : ∀ a ∈ maximalIdeal A, a • p = 0) :
    ResidueField A →ₗ[A] P := by
  let z : A →ₗ[A] P :=
    { toFun := fun a => a • p
      map_add' := by
        intro a b
        simp [add_smul]
      map_smul' := by
        intro a b
        simp [smul_smul, mul_comm] }
  have hker : maximalIdeal A ≤ LinearMap.ker z := by
    intro a ha
    exact hpann a ha
  -- Proof comment: the scalar line `A → P`, `a ↦ a • p`, factors through the residue field
  -- because every element of the maximal ideal kills `p`.
  exact (maximalIdeal A).liftQ z hker

/-- Helper for Lemma 10.163.1: the quotient-descended residue-field line sends `1` to the chosen
annihilated element. -/
@[simp] lemma residueField_to_module_map_of_annihilated_apply_one
    {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Type*} [AddCommGroup P] [Module A P]
    (p : P) (hpann : ∀ a ∈ maximalIdeal A, a • p = 0) :
    residueField_to_module_map_of_annihilated (A := A) (P := P) p hpann 1 = p := by
  -- Proof comment: `ResidueField A` is definitionally the quotient `A ⧸ maximalIdeal A`, so the
  -- descended map evaluates on `1` by the quotient computation rule for `Submodule.liftQ`.
  let z : A →ₗ[A] P :=
    { toFun := fun a => a • p
      map_add' := by
        intro a b
        simp [add_smul]
      map_smul' := by
        intro a b
        simp [smul_smul] }
  have hker : maximalIdeal A ≤ LinearMap.ker z := by
    intro a ha
    exact hpann a ha
  change (maximalIdeal A).liftQ z hker (Ideal.Quotient.mk (maximalIdeal A) 1) = p
  simpa [z] using (Submodule.liftQ_apply (p := maximalIdeal A) z (x := (1 : A)))

/-- Helper for Lemma 10.163.1: if the chosen element is nonzero, the induced residue-field line is
injective. -/
lemma residueField_to_module_map_of_annihilated_injective
    {A : Type*} [CommRing A] [IsLocalRing A]
    {P : Type*} [AddCommGroup P] [Module A P]
    {p : P} (hp : p ≠ 0) (hpann : ∀ a ∈ maximalIdeal A, a • p = 0) :
    Function.Injective (residueField_to_module_map_of_annihilated (A := A) (P := P) p hpann) := by
  -- Proof comment: represent a residue-field class by `a : A`; if its image is zero and `a`
  -- avoids the maximal ideal, then `a` is a unit, so `a • p = 0` forces `p = 0`, contradicting
  -- the chosen nonzero witness.
  intro x y hxy
  have hsub :
      residueField_to_module_map_of_annihilated (A := A) (P := P) p hpann (x - y) = 0 := by
    simpa [map_sub, hxy]
  have hxy_zero : x - y = 0 := by
    obtain ⟨a, haeq⟩ := IsLocalRing.residue_surjective (R := A) (x - y)
    have hsmul : a • p = 0 := by
      have hsub' :
          residueField_to_module_map_of_annihilated (A := A) (P := P) p hpann
            (IsLocalRing.residue A a) = 0 := by
        simpa [haeq] using hsub
      calc
        a • p = a • residueField_to_module_map_of_annihilated
            (A := A) (P := P) p hpann 1 := by
          rw [residueField_to_module_map_of_annihilated_apply_one]
        _ = residueField_to_module_map_of_annihilated
            (A := A) (P := P) p hpann (a • 1) := by
          rw [LinearMap.map_smul]
        _ = residueField_to_module_map_of_annihilated
            (A := A) (P := P) p hpann (IsLocalRing.residue A a) := by
          congr 1
          simp [Algebra.smul_def, IsLocalRing.residue]
        _ = 0 := hsub'
    have hres0 : IsLocalRing.residue A a = 0 := by
      by_cases ha : a ∈ maximalIdeal A
      · exact (IsLocalRing.residue_eq_zero_iff (R := A) a).2 ha
      · have hunit : IsUnit a := (IsLocalRing.notMem_maximalIdeal (R := A)).1 ha
        exact False.elim <| hp <| (hunit.smul_eq_zero).1 hsmul
    simpa [haeq] using hres0
  exact sub_eq_zero.mp hxy_zero

/-- Helper for Lemma 10.163.1: the nonzero element `m : M` defines the comparison
`N / 𝔪_R N → N ⊗[R] M` by tensoring with `m`. -/
noncomputable def source_quotient_to_tensor_map (z : ResidueField R →ₗ[R] M) :
    N ⧸ (maximalIdeal R • (⊤ : Submodule R N)) →ₗ[R] N ⊗[R] M :=
  -- Proof comment: rewrite `N / 𝔪_R N` as `κ(R) ⊗[R] N`, tensor the residue-field line
  -- `z : κ(R) → M` on the left factor, and finally commute the tensor factors.
  (TensorProduct.comm R M N).toLinearMap.comp <|
    (z.rTensor N).comp <|
      (TensorProduct.quotTensorEquivQuotSMul N (maximalIdeal R)).symm.toLinearMap

/-- Helper for Lemma 10.163.1: on quotient representatives, the source quotient-to-tensor map
sends `n` to the pure tensor `n ⊗ z(1)`. -/
@[simp] lemma source_quotient_to_tensor_map_apply_mk
    (z : ResidueField R →ₗ[R] M) (n : N) :
    source_quotient_to_tensor_map (R := R) (N := N) (M := M) z (Submodule.Quotient.mk n) =
      n ⊗ₜ[R] z 1 := by
  -- Proof comment: the quotient class of `n` corresponds to `1 ⊗ n` under
  -- `quotTensorEquivQuotSMul`; tensoring with `z` gives `z 1 ⊗ n`, and the commutor swaps the
  -- two tensor factors.
  change
    (TensorProduct.comm R M N)
        ((z.rTensor N)
          ((TensorProduct.quotTensorEquivQuotSMul N (maximalIdeal R)).symm
            (Submodule.Quotient.mk n))) =
      n ⊗ₜ[R] z 1
  rw [TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  rfl

/-- Helper for Lemma 10.163.1: tensoring the quotient comparison with an injective residue-field
line remains injective because `N` is flat over `R`. -/
lemma source_quotient_to_tensor_map_injective {z : ResidueField R →ₗ[R] M}
    (hz_inj : Function.Injective z) :
    Function.Injective (source_quotient_to_tensor_map (R := R) (N := N) (M := M) z) := by
  -- Proof comment: the quotient/tensor comparison is a linear equivalence, and flatness of `N`
  -- preserves injectivity of the residue-field line after right tensoring.
  exact (TensorProduct.comm R M N).injective.comp <|
    (Module.Flat.rTensor_preserves_injective_linearMap (M := N) z hz_inj).comp <|
      (TensorProduct.quotTensorEquivQuotSMul N (maximalIdeal R)).symm.injective

end
