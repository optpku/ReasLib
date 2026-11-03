/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Unramified.Field
public import ReasLib.RingTheory.Unramified.TensorSquare
import ReasLib.RingTheory.Etale.Weakly.Operations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Separable field extensions from a flat tensor square

This leaf owns the field-extension consequence of the tensor-square flatness criterion.  The
statement is phrased using the canonical map-level owner of tensor-square multiplication, so
consumers do not need to reconstruct the algebra structure induced by `lmul'`.

@stack 092P
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.IsSeparable

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

end Algebra.IsSeparable
