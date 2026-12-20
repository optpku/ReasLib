/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.MvPolynomial.RelationParameter

/-!
# Tensor products of polynomial relation parameters

This module gives the evaluation map for a polynomial relation-parameter
algebra and records its exactness and coefficient-specialization properties.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace MvPolynomial.RelationParameter

/-- Evaluation of polynomials over the relation-parameter algebra in the tensor product of
the presented algebra with that coefficient algebra. -/
noncomputable def evaluationMap
    {C : Type u} {B : Type v} [CommRing C] [CommRing B] [Algebra C B]
    {n m K : ℕ} (x : Fin n → B) (f : Fin m → MvPolynomial (Fin n) C)
    (Ω : Finset (Fin n →₀ ℕ)) :
    MvPolynomial (Fin n) (CoefficientAlgebra C K f Ω) →+*
      B ⊗[C] CoefficientAlgebra C K f Ω :=
  MvPolynomial.eval₂Hom
    (Algebra.TensorProduct.includeRight :
      CoefficientAlgebra C K f Ω →ₐ[C] B ⊗[C] CoefficientAlgebra C K f Ω).toRingHom
    (fun i ↦ (Algebra.TensorProduct.includeLeft :
      B →ₐ[C] B ⊗[C] CoefficientAlgebra C K f Ω) (x i))

end MvPolynomial.RelationParameter
