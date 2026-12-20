/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Morita/SimpleRing.lean
-/

module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.RingTheory.Morita.Matrix
public import Mathlib.Algebra.Field.Basic

/-! # Scalar towers for the column module of a matrix algebra -/

@[expose] public section

universe w u v

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A]

namespace IsSimpleRing

open Matrix.Module

scoped instance isScalarTower_compHom_pi {n : ℕ} (D : Type w) [DivisionRing D]
    [Algebra k D] (wdb : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) :
    let := Module.compHom (Fin n → D) wdb.toRingEquiv.toRingHom
    IsScalarTower k A (Fin n → D) :=
  let := Module.compHom (Fin n → D) wdb.toRingEquiv.toRingHom
  ⟨fun a b x ↦ show wdb (a • b) • x = _ by
    rw [map_smul, Algebra.smul_def, mul_smul, algebraMap_smul]; rfl⟩

scoped instance smulCommClass_compHom_pi {n : ℕ} (D : Type w) [DivisionRing D]
    [Algebra k D] (wdb : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) :
    let := Module.compHom (Fin n → D) wdb.toRingEquiv.toRingHom
    SMulCommClass A k (Fin n → D) :=
  let := Module.compHom (Fin n → D) wdb.toRingEquiv.toRingHom
  ⟨fun a b x ↦ show wdb a • b • x = b • wdb a • x by ext; simp [Finset.smul_sum]⟩

end IsSimpleRing
