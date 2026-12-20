/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Inertia

@[expose] public section

/-!
# Cotangent representation of ideal inertia

For an ideal `I` preserved by an algebra action, inertia acts on `I.Cotangent = I / I²`.
The quotient-linear compatibility is recorded separately from the underlying transport so that
the latter can be reused over any smaller scalar ring.
@stack 09EE
-/

universe u v

namespace Ideal.Cotangent

variable {A : Type u}
variable [CommRing A]
variable {G : Type*} [Group G] [MulSemiringAction G A]

/-- The explicit map on `I / I²` induced by an inertia element. -/
@[stacks 09EE "inertia map on the cotangent module"]
noncomputable def inertiaMap (I : Ideal A) (σ : I.inertia G) :
    I.Cotangent →ₗ[ℤ] I.Cotangent :=
  Ideal.mapCotangent I I (MulSemiringAction.toAlgEquiv ℤ A (σ : G)).toAlgHom
    fun x hx ↦ Ideal.smul_mem_of_mem_inertia I σ ⟨x, hx⟩

end Ideal.Cotangent
