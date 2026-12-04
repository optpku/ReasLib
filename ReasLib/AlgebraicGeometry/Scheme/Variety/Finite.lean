/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties

/-!
# Imports for finite morphisms of varieties

This module reexports finite morphisms of schemes and properties of their
underlying maps of topological spaces, together with the standard classes
of varieties over a field, including projective varieties. It also brings
in algebraically closed fields and Jacobson spaces for studying closed points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.ProjectiveVariety

end AlgebraicGeometry.ProjectiveVariety
