/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Relative associated points, tensor products, and pullback

This module collects the relative associated point, Noetherian scheme, and
relative flatness imports used in studying tensor products with pulled-back
modules. It re-exports the monoidal context for scheme modules, including the
symmetric tensor product and internal Hom.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

namespace relativeAssassin

end relativeAssassin

end AlgebraicGeometry.Scheme.Modules
