/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

/-!
# Support of quasi-coherent modules

This module re-exports the support of a scheme module, the set of points
where its stalk is nonzero. Its imports also include quasi-coherent
modules, finite presentability, Serre classes, and closure of object
properties under colimits of a fixed shape.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

end AlgebraicGeometry.Scheme.QCoh
