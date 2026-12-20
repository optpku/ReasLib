/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Basic
public import ReasLib.Algebra.Module.Reflexive.Relative

/-!
# Ordinary and relative reflexivity can differ

This file gives an explicit numerical semigroup ring whose dualizing ideal is reflexive relative
to itself but is not reflexive with respect to the ring.
-/

@[expose] public section

universe u

namespace Module.RelativeReflexivityCounterexample

-- The algebra and ideal structures over an arbitrary field are not computable uniformly.
noncomputable section

variable (k : Type u) [Field k]

/-- The subalgebra `k[t³, t⁴, t⁵]` of the polynomial ring `k[t]`. -/
def ring : Subalgebra k (Polynomial k) :=
  Algebra.adjoin k
    ({(Polynomial.X : Polynomial k) ^ 3, (Polynomial.X : Polynomial k) ^ 4,
      (Polynomial.X : Polynomial k) ^ 5} : Set (Polynomial k))

/-- The ideal `(t³, t⁴)` in the numerical semigroup ring `k[t³, t⁴, t⁵]`. -/
def dualizingIdeal : Ideal (ring k) :=
  Ideal.span
    ({(⟨(Polynomial.X : Polynomial k) ^ 3, Algebra.subset_adjoin (by simp)⟩ : ring k),
      (⟨(Polynomial.X : Polynomial k) ^ 4, Algebra.subset_adjoin (by simp)⟩ : ring k)} :
      Set (ring k))

end

end RelativeReflexivityCounterexample

end Module
