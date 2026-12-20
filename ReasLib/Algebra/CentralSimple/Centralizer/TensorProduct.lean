/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/SimpleRing/Centralizer.lean
-/

module

public import ReasLib.Algebra.CentralSimple.Centralizer.Simplicity

/-! # Tensor decomposition by a central simple subalgebra -/

@[expose] public section

open scoped TensorProduct

variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- An element of a subalgebra commutes with every element of its centralizer. -/
theorem Subalgebra.centralizer_commutes {B : Subalgebra F A} (b : B)
    (c : Subalgebra.centralizer F (B : Set A)) : Commute (b : A) (c : A) :=
  c.2 b b.2

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- A finite-dimensional central simple algebra decomposes as the tensor product of any
central simple subalgebra and its centralizer. -/
@[stacks 074U]
noncomputable def Subalgebra.tensorCentralizerEquiv [FiniteDimensional F A]
    (B : Subalgebra F A) [IsSimpleRing B] [Algebra.IsCentral F B] :
    A ≃ₐ[F] B ⊗[F] Subalgebra.centralizer F (B : Set A) :=
  have hSimple := B.centralizer_isSimple
  (AlgEquiv.ofBijective
    (Algebra.TensorProduct.lift B.val (Subalgebra.centralizer F (B : Set A)).val
      fun b c ↦ Subalgebra.centralizer_commutes b c)
    (AlgHom.bijective_of_finrank_eq _ (by
      rw [Module.finrank_tensorProduct, ← B.finrank_centralizer_mul_finrank, mul_comm]))).symm
