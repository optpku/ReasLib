/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Curve.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Flatness and nonconstant morphisms of curves

This module re-exports flatness for scheme morphisms, which can be checked on
stalk maps, and normality for schemes, which is defined on local rings. It also
re-exports the theory of curves and nonconstant morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace IsNonconstant

end IsNonconstant

end AlgebraicGeometry.Scheme.Hom
