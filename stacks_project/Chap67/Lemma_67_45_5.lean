/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite.BaseChange
import StacksCheckRecall

/-!
# Base change of integral and finite morphisms of algebraic spaces

The base change of an integral (resp. finite) morphism of algebraic spaces by
any morphism of algebraic spaces is again integral (resp. finite).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.45.5 (1): The base change of an integral morphism of algebraic
spaces is integral. -/

/- Lemma 67.45.5 (2): The base change of a finite morphism of algebraic spaces
is finite. -/

end AlgebraicGeometry.AlgebraicSpace
