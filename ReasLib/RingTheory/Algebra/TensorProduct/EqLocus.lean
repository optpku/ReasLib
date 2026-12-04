/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import ReasLib.RingTheory.Algebra.TensorProduct.RingHom

/-!
# Subrings and tensor-product comparison maps

This module re-exports basic subring theory and the ring-homomorphism API for
tensor products. The latter includes restriction to either factor or to the base
ring, tensor products associated to spans of ring homomorphisms, and the
comparison maps induced by commutative squares.
-/

@[expose] public section

universe u v

namespace Algebra.TensorProduct.RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

end Algebra.TensorProduct.RingHom
