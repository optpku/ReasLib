/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction
import StacksCheckRecall

open CategoryTheory

universe u

/- Definition 78.17.2: the morphism `AlgebraicGeometry.GroupoidAlgebraicSpace.pullbackHom G g`
is the restriction of the groupoid in algebraic spaces `G` along `g : U' ⟶ U` over `B`.
The source sometimes writes `R' = R|_{U'}` for `(pullback G g).R`. -/

/- Companion recall: `pullbackHom G g` uses `g` on objects and the canonical pullback
projection on arrows. -/

/- Companion recall: the arrow space of `G.pullback g` is the pulled-back relation object
corresponding to the notation `R|_{U'}`. -/

