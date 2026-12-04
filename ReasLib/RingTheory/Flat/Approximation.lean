/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Flatness, finite presentation, and filtered colimits

This module re-exports the category of commutative algebras over a fixed ring, finite
type and finite presentation for algebras, and flatness for modules. It also re-exports
the construction of object properties defined by filtered colimits, together with basic
results and definitions on Noetherian rings and modules, Krull dimension, residue fields,
characteristic zero, and integers modulo an integer.
-/

@[expose] public section

universe u

namespace Algebra.FlatApproximation

end Algebra.FlatApproximation
