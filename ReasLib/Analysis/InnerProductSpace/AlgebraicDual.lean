/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Riesz representation in the algebraic dual

In a finite-dimensional real inner product space, `dual_to_vector` assigns
each algebraic linear functional its Riesz representing vector, and
`toDualMap` recovers the functional from that vector. Pulling back a Riesz
functional along a linear map corresponds to applying the adjoint to its
representing vector.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 15.
-/

@[expose] public section

noncomputable section

open InnerProductSpace (toDualMap)

/-- Pulling back the Riesz functional of `y` along `L` gives the Riesz functional
of `L.adjoint y` in the algebraic dual. -/
lemma dualMap_toDualMap_eq_toDualMap_adjoint
    {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) (y : F) :
    (L.dualMap (toDualMap ℝ F y) : Module.Dual ℝ E) =
      toDualMap ℝ E (L.adjoint y) := by
  -- Compare both dual functionals pointwise and rewrite the pairing through the adjoint.
  ext x
  simp [LinearMap.dualMap_apply, InnerProductSpace.toDualMap_apply_apply, L.adjoint_inner_left]

/-- The Fréchet–Riesz representing vector of an algebraic linear functional on a
finite-dimensional real inner-product space. -/
def dual_to_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g : Module.Dual ℝ E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap g)

/-- The Riesz functional of the representing vector of `g` recovers `g` in the algebraic dual. -/
lemma toDualMap_dual_to_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (g : Module.Dual ℝ E) :
    (toDualMap ℝ E (dual_to_vector g) : Module.Dual ℝ E) = g := by
  -- Evaluate both functionals on an arbitrary test vector and cancel the Riesz equivalence.
  ext x
  simp [dual_to_vector, InnerProductSpace.toDualMap_apply_apply,
    InnerProductSpace.toDual_symm_apply]

end
end
