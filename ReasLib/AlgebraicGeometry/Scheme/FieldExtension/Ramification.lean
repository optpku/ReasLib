/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Stalk.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Ramification and field extension for curves

This module re-exports Mathlib's theory of smooth morphisms, separable
closures, and ramification of ideals in ring extensions. It also re-exports
the setup for schemes over a field and curves as one-dimensional varieties,
along with the stalk and residue-field maps for field-extension base change.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
