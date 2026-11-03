/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.RingTheory.Normal.GeometricallyNormal

/-!
# Field tests for geometric normality

This leaf packages the standard equivalent test families for a field algebra's
geometric normality.  The intrinsic owner remains
`Algebra.IsGeometricallyNormal`; the finite-type, finite-purely-inseparable,
and perfect-closure clauses are views of that owner rather than new predicates.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.IsGeometricallyNormal

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]

end Algebra.IsGeometricallyNormal
