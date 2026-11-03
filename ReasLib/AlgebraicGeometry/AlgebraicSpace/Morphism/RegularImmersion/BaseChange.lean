/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RegularImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion.BaseChange

/-!
# Flat base change of regular immersions of algebraic spaces

Koszul-regular, `H₁`-regular, and quasi-regular immersions of algebraic
spaces are preserved by base change along a flat morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsKoszulRegularImmersion

end AlgebraicGeometry.AlgebraicSpace.IsKoszulRegularImmersion

namespace AlgebraicGeometry.AlgebraicSpace.IsH1RegularImmersion

end AlgebraicGeometry.AlgebraicSpace.IsH1RegularImmersion

namespace AlgebraicGeometry.AlgebraicSpace.IsQuasiRegularImmersion

end AlgebraicGeometry.AlgebraicSpace.IsQuasiRegularImmersion
