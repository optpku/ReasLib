/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InfinitesimalSection.Composition

/-!
# Composition of infinitesimal source sections is addition of parameters

The canonical perturbation bijection carries parameter addition to section composition.
-/

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.GroupoidAlgebraicSpace
open CategoryTheory.Preadditive

universe u

/- Lemma 79.5.2: The bijection 79.5.1.1 is an isomorphism of groups. -/

/- The perturbation correspondence is bijective, with uniqueness in both directions. -/

/- The zero parameter corresponds to the identity section. -/

/- The parameter of a composite is the sum of the parameters of its factors. -/

