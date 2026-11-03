/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/-- The affine cyclic-cover algebra over `A ⊗_k k[[π]]` defined by `x^n = π f`,
where `f` is a unit of `A`. -/
@[reducible]
def ramifiedCyclicCoverAlgebra (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (n : ℕ) (f : Aˣ) :=
  AdjoinRoot (Polynomial.X ^ n - Polynomial.C
    (TensorProduct.tmul k (f : A) (PowerSeries.X : PowerSeries k)))

/-- The distinguished root of `x^n - π f` in the affine cyclic-cover algebra. -/
def ramifiedCyclicCoverRoot (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (n : ℕ) (f : Aˣ) : ramifiedCyclicCoverAlgebra k A n f :=
  AdjoinRoot.root (Polynomial.X ^ n - Polynomial.C
    (TensorProduct.tmul k (f : A) (PowerSeries.X : PowerSeries k)))

end AlgebraicGeometry.Curve
