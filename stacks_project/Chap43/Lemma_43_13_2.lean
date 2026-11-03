/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.InverseImageDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 43.13.2 (1): if a regular immersion of varieties has codimension `c`, then every
irreducible component of the scheme-theoretic inverse image of a `d`-dimensional subvariety
has dimension at least `d - c`. -/

/- Lemma 43.13.2 (2): if a local complete-intersection morphism of varieties has virtual
relative dimension `r`, then every irreducible component of the scheme-theoretic inverse
image of a `d`-dimensional subvariety has dimension at least `d + r`. -/

end AlgebraicGeometry.SchemeOverField
