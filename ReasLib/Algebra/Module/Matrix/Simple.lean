/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Morita/Matrix.lean
-/

module

public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.RingTheory.Morita.Matrix
public import Mathlib.RingTheory.SimpleRing.DivisionRing

/-!
# Simple modules for a full matrix ring and a Wedderburn presentation
-/

@[expose] public section

universe u v w

/-- The column module over a matrix algebra over a division ring is simple. -/
instance IsSimpleModule.matrix_fin {n : ℕ} [NeZero n] (D : Type v) [DivisionRing D] :
    IsSimpleModule (Matrix (Fin n) (Fin n) D) (Fin n → D) :=
  IsSimpleModule.obj_of_isEquivalence (ModuleCat.matrixEquivalence D (ι := Fin n) 0).functor
    (ModuleCat.of D D)

/-- Simplicity of the column module pulled back along a Wedderburn presentation. -/
@[stacks 074E "(4) first part"]
lemma IsSimpleModule.of_wedderburn (k A : Type*) [Field k] [Ring A] [Algebra k A] {n : ℕ} [NeZero n]
    (D : Type w) [DivisionRing D] [Algebra k D] (wdb : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) :
    let : Module A (Fin n → D) := Module.compHom _ wdb.toRingEquiv.toRingHom
    IsSimpleModule A (Fin n → D) :=
  IsSimpleModule.obj_of_isEquivalence
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv wdb.toRingEquiv).functor
    (ModuleCat.of (Matrix (Fin n) (Fin n) D) (Fin n → D))
