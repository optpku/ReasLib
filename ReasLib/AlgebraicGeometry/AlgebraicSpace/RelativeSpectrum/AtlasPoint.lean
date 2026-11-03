/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.AtlasMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Functor

/-!
# The concrete atlas point in the original relative-spectrum functor

The constructed scheme and its actual global algebra map give a point in the
original descended atlas encoding. Yoneda turns this supplied point into the
atlas natural transformation, preserving the original functor of points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
