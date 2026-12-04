/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.RingHom.PurelyInseparable

/-!
# Imports for local dimension and strict henselization

This module gathers dimension theory for locally algebraic schemes over a field
and strict henselizations of local rings. It also re-exports commutative
algebras, filtered categories and colimit presentations, separable closures,
and purely inseparable ring maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
