/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Precoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Fppf precoverage on algebraic spaces

The fppf covering families of algebraic spaces over a scheme `S` are the jointly
surjective families of morphisms that are flat and locally of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

noncomputable section

namespace FppfCovering

end FppfCovering

namespace FppfCover

end FppfCover

end

end AlgebraicGeometry.AlgebraicSpace
