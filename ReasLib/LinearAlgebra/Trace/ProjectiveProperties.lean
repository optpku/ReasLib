/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite-projective traces and tensor products

This module re-exports the finite-projective trace interface together with results
on tensor products in scalar towers and on finite generation of tensor products.
These imports provide the setting for studying traces of endomorphisms over a
commutative base ring.
-/

@[expose] public section

universe u v w

namespace LinearMap.FiniteProjective

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]
  [Module.Finite A M] [Module.Projective A M]
variable {N : Type w} [AddCommGroup N] [Module A N]
  [Module.Finite A N] [Module.Projective A N]

end LinearMap.FiniteProjective
