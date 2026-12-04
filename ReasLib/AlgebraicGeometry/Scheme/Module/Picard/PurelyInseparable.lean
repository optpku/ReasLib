/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.FieldExtension
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Imports for Picard groups under purely inseparable extension

This module re-exports Picard-group pullback under field extension and the theory of
purely inseparable extensions. It also exports module torsion, schemes over a field,
and the algebra of global sections relative to an affine base.
-/

@[expose] public section

open CategoryTheory AddSubgroup
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FieldExtension

end AlgebraicGeometry.FieldExtension
