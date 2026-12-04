/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Flatness of modules and scheme morphisms

This module re-exports relative flatness of scheme modules and flatness of
scheme morphisms for use with composites. At a point, these interfaces
concern flatness of the module stalk over the base local ring and flatness
of the induced map on local rings, respectively.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
