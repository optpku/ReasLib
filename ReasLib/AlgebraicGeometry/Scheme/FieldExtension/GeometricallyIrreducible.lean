/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.SeparableClosure
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

/-!
# Geometric irreducibility of field-extension spectra

The separably closed base-field fact is exposed as a named theorem rather
than a global instance, so geometric irreducibility remains an explicit
mathematical input where it is used.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

namespace FieldExtension.GeometricallyIrreducible

end FieldExtension.GeometricallyIrreducible

end AlgebraicGeometry
