/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Points
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 78.17.1 (1): restriction along `g : U' ⟶ U` gives a groupoid in algebraic spaces
whose composition is induced canonically from the original composition. -/

/- Companion check: `AlgebraicGeometry.GroupoidAlgebraicSpace.pullback_c G g` identifies
the restricted composition with the canonical pullback composition. -/

/- Companion check: the restricted arrow space has the iterated fibre-product presentation
from the two displayed pullback squares. -/

/- Lemma 78.17.1 (2): the projections from the restricted object and arrow spaces define a
morphism to the original groupoid in algebraic spaces. -/

/- Lemma 78.17.1 (3): on every scheme of points over `B`, the canonical functor identifies
with the restriction of the original groupoid along the induced object map. -/

