/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import Mathlib.CategoryTheory.Sites.Sieves.Shrink
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard

/-!
# Standard finite affine covers and scheme precoverages

This module reexports jointly surjective scheme covers defined by a morphism
property, together with sieves and presieves. It also exposes the standard
finite affine cover conditions for the Zariski, étale, smooth, syntomic, and
fppf precoverages and their comparison with the big fppf precoverage.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.StandardTopology

end AlgebraicGeometry.StandardTopology
