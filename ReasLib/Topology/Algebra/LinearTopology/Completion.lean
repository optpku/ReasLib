/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Completion of a linearly topologized module

The completion of a linearly topologized module is the inverse limit of the discrete
quotients `M ⧸ U` as `U` runs through open submodules.
-/

@[expose] public section

noncomputable section

universe u v w

open scoped Topology

namespace IsLinearTopology

section induced

variable {R : Type u} {M : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsLinearTopology R M]

end induced

/-- The completion of a linearly topologized module, as the compatible families in its
   discrete quotients by open submodules. -/
def Completion (R : Type u) (M : Type v)
    [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsLinearTopology R M] :=
  { f : ∀ U : {U : Submodule R M // IsOpen (U : Set M)}, M ⧸ U.1 //
    ∀ (U U' : {U : Submodule R M // IsOpen (U : Set M)}) (h : U.1 ≤ U'.1),
      Submodule.factor h (f U) = f U' }

namespace Completion

variable {R : Type u} {M : Type v}
variable [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsLinearTopology R M]

/-- Zero is the compatible family of zero elements in all discrete quotients. -/
instance instZero : Zero (Completion R M) where
  zero := ⟨0, fun _ _ h ↦ map_zero (Submodule.factor h)⟩

/-- Addition of compatible families is defined pointwise in the discrete quotients. -/
instance instAdd : Add (Completion R M) where
  add x y :=
    ⟨x.1 + y.1, fun U U' h ↦
      (map_add (Submodule.factor h) (x.1 U) (y.1 U)).trans
        (congrArg₂ HAdd.hAdd (x.2 U U' h) (y.2 U U' h))⟩

/-- Negation of compatible families is defined pointwise in the discrete quotients. -/
instance instNeg : Neg (Completion R M) where
  neg x :=
    ⟨-x.1, fun U U' h ↦
      (map_neg (Submodule.factor h) (x.1 U)).trans (congrArg Neg.neg (x.2 U U' h))⟩

/-- Subtraction of compatible families is defined pointwise in the discrete quotients. -/
instance instSub : Sub (Completion R M) where
  sub x y :=
    ⟨x.1 - y.1, fun U U' h ↦
      (map_sub (Submodule.factor h) (x.1 U) (y.1 U)).trans
        (congrArg₂ HSub.hSub (x.2 U U' h) (y.2 U U' h))⟩

/-- Natural-number scalar multiplication of compatible families is pointwise. -/
instance instNSmul : SMul ℕ (Completion R M) where
  smul n x :=
    ⟨n • x.1, fun U U' h ↦
      (map_nsmul (Submodule.factor h) n (x.1 U)).trans (congrArg (n • ·) (x.2 U U' h))⟩

/-- Integer scalar multiplication of compatible families is pointwise. -/
instance instZSmul : SMul ℤ (Completion R M) where
  smul n x :=
    ⟨n • x.1, fun U U' h ↦
      (map_zsmul (Submodule.factor h) n (x.1 U)).trans (congrArg (n • ·) (x.2 U U' h))⟩

/-- Scalar multiplication by the base ring on compatible families is pointwise. -/
instance instSMul : SMul R (Completion R M) where
  smul r x :=
    ⟨r • x.1, fun U U' h ↦
      (map_smul (Submodule.factor h) r (x.1 U)).trans (congrArg (r • ·) (x.2 U U' h))⟩

/-- The completion is an abelian group under its pointwise operations. -/
instance instAddCommGroup : AddCommGroup (Completion R M) :=
  Subtype.val_injective.addCommGroup (fun x : Completion R M ↦ x.1)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The completion is an `R`-module under its pointwise operations. -/
instance instModule : Module R (Completion R M) :=
  Subtype.val_injective.module R
    { toFun := Subtype.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

/-- The completion carries the topology induced by its projections to the discrete quotients. -/
instance instTopologicalSpace : TopologicalSpace (Completion R M) :=
  TopologicalSpace.induced Subtype.val <|
    ⨅ U : {U : Submodule R M // IsOpen (U : Set M)},
      TopologicalSpace.induced (fun f ↦ f U) (⊥ : TopologicalSpace (M ⧸ U.1))

/-- The canonical map sends an element to its compatible family of quotient classes. -/
def of : M →ₗ[R] Completion R M where
  toFun x := ⟨fun U ↦ U.1.mkQ x, fun _ _ h ↦ Submodule.factor_mk h x⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The projection from the completion to the quotient associated to an open submodule. -/
def π (U : Submodule R M) (hU : IsOpen (U : Set M)) : Completion R M →ₗ[R] M ⧸ U where
  toFun f := f.1 ⟨U, hU⟩
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

section mapBetween
variable {N : Type w}
variable [AddCommGroup N] [Module R N] [TopologicalSpace N] [IsLinearTopology R N]

/-- A continuous linear map induces a linear map between the corresponding completions. -/
def map (f : M →ₗ[R] N) (hf : Continuous f) : Completion R M →ₗ[R] Completion R N where
  toFun x :=
    ⟨fun V ↦
      Submodule.mapQ (Submodule.comap f V.1) V.1 f le_rfl
        (x.1 ⟨Submodule.comap f V.1, hf.isOpen_preimage (V.1 : Set N) V.2⟩),
      by
        intro V V' inclusion
        have preimage_inclusion : Submodule.comap f V.1 ≤ Submodule.comap f V'.1 :=
          Submodule.comap_mono inclusion
        have commute (value : M ⧸ Submodule.comap f V.1) :
            Submodule.factor inclusion
                (Submodule.mapQ (Submodule.comap f V.1) V.1 f le_rfl value) =
              Submodule.mapQ (Submodule.comap f V'.1) V'.1 f le_rfl
                (Submodule.factor preimage_inclusion value) := by
          induction value using Submodule.Quotient.induction_on with
          | H representative => rfl
        rw [commute, x.2
          ⟨Submodule.comap f V.1, hf.isOpen_preimage (V.1 : Set N) V.2⟩
          ⟨Submodule.comap f V'.1, hf.isOpen_preimage (V'.1 : Set N) V'.2⟩
          preimage_inclusion]⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    funext V
    exact (Submodule.mapQ (Submodule.comap f V.1) V.1 f le_rfl).map_add _ _
  map_smul' := by
    intro r x
    apply Subtype.ext
    funext V
    exact (Submodule.mapQ (Submodule.comap f V.1) V.1 f le_rfl).map_smul r _

end mapBetween

end Completion

end IsLinearTopology
