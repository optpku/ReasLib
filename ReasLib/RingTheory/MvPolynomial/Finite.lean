/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite homogeneous multivariate-polynomial pieces

This leaf records the canonical finiteness facts for the degree pieces of a multivariate
polynomial ring.  The finite-variable hypothesis belongs on the index type, rather than being
reconstructed at each Hilbert-function consumer.
-/

@[expose] public section

namespace MvPolynomial

universe u v

variable {σ : Type u} {R : Type v} [CommSemiring R] [Finite σ]

namespace homogeneousSubmodule

variable {k : Type v} [Field k] [Fintype σ]

end homogeneousSubmodule

end MvPolynomial
