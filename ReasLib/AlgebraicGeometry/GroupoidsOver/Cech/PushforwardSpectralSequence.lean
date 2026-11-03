/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cech.SpectralSequence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage

/-!
# The relative Čech-to-pushforward spectral sequence

A composable pair of 1-morphisms of categories fibred in groupoids, with the
first covering by essential image, having equalizers on the source, and
faithful, yields a first-quadrant spectral sequence of abelian sheaves from
higher direct images along `g ∘ f_p` to the higher direct images of `g`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits FiberedCategoryOver.Groupoids
open scoped Bicategory Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {U X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
