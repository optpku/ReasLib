/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.RelativeEulerCharacteristic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage.ProperOverField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-!
# Euler characteristics of higher direct images

The Euler characteristic of a coherent module on an algebraic space proper over a
field is the alternating sum of the Euler characteristics of its higher direct
images along a morphism to another algebraic space proper over that field.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open scoped AlgebraicGeometry BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

end AlgebraicGeometry.AlgebraicSpace
