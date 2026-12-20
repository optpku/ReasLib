/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAction
public import ReasLib.RingTheory.Invariant.FixedPoints

@[expose] public section

/-!
# Fixed-subring specialization of the invariant tensor API

The reusable tensor action, fixed subalgebra, coefficient-lifting, and kernel
infrastructure live in the generic `Algebra.TensorProduct.RightAction` and
`Algebra.IsInvariant.TensorProduct` leaves.  This file keeps the short
fixed-subring names used by Chapter 15 as thin source-facing bridges.

@stack 0BRG
-/

open Polynomial
open Algebra.TensorProduct.RightAction
open scoped TensorProduct Algebra.TensorProduct.RightAction

universe u v w

namespace FixedPoints.Tensor

variable {R : Type u} {G : Type v} {A : Type w}
variable [CommRing R] [Group G] [MulSemiringAction G R]
variable [CommRing A] [Algebra (FixedPoints.subring R G) A]

/-- The canonical base-change tensor product over the fixed-point subring. -/
@[stacks 0BRG "fixed-point tensor base change",
  stacks 0BRH "fixed-point tensor base change"]
abbrev baseChange := A ⊗[FixedPoints.subring R G] R

-- Proof strategy: unfold `fixedPointsMap`, `fixed`, and `baseChange`, then apply
-- `Algebra.TensorProduct.RightAction.coe_toFixed`.

-- Proof strategy: unfold the three specialization abbreviations and use
-- `Algebra.TensorProduct.RightAction.val_comp_toFixed`.

variable [Finite G]

-- Proof strategy: obtain the canonical fixed-subalgebra identity from
-- `Algebra.IsInvariant.TensorProduct.exists_monic`, using
-- `FixedPoints.subring_isInvariant`.  Map that identity through the fixed-subalgebra subtype and
-- simplify `Polynomial.map_map` with `fixedPointsMap_val_comp`.

-- Proof strategy: unfold the fixed-subring specialization and apply
-- `Algebra.IsInvariant.TensorProduct.exists_monic` with the canonical
-- `FixedPoints.subring_isInvariant` instance.

-- Proof strategy: specialize `Algebra.IsInvariant.TensorProduct.kernel_pow` to
-- `S = FixedPoints.subring R G` and `B = R`; the subtype algebra map supplies the canonical
-- `FaithfulSMul` instance.

-- Proof strategy: use `Algebra.TensorProduct.RightAction.ker_toFixed` to transport `a` to the
-- kernel of `fixedPointsMap`, apply `kernel_pow`, and retain the same underlying element of `A`.

-- Proof strategy: package `a` with `ha` as a kernel element and apply `kernel_pow`.

end FixedPoints.Tensor
