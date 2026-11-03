/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Split
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Torsor

/-!
# Classification of square-zero algebra extensions of ringed spaces

The split extension canonically identifies the Ext¹ group of the naive cotangent complex
with isomorphism classes of relative square-zero algebra extensions with fixed kernel.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

variable {S X : RingedSpace.{u}} (f : X ⟶ S) (G : X.Modules)

end Solution
end AlgebraicGeometry.RingedSpace.Thickening
