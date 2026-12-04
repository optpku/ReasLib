/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.DimensionOne

/-!
# Flat base change and higher direct images of the structure sheaf

This module re-exports the underived base-change map for module sheaves on ringed spaces,
relative flatness of module sheaves, and flat morphisms of schemes. It also exports the
cohomology and vanishing APIs for higher direct images in the setting of proper morphisms
with fibers of dimension at most one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

end AlgebraicGeometry.Scheme.HigherDirectImage
