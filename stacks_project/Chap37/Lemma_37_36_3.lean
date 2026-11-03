/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Branch
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme

universe u v

/- Lemma 37.36.3 (1): the number of branches of a fibre at the selected point is the
supremum of the numbers of irreducible components through the selected points of fibres of
elementary étale neighbourhoods. -/

/- Lemma 37.36.3 (2): the number of geometric branches of a fibre at the selected point is
the supremum of the numbers of irreducible components through the selected points of fibres
of étale neighbourhoods. -/

/- Lemma 37.36.3 (3): a fibre is unibranch at the selected point exactly when every
elementary étale neighbourhood has a fibre with a unique irreducible component through its
selected point. -/

/- Lemma 37.36.3 (4): a fibre is geometrically unibranch at the selected point exactly when
every étale neighbourhood has a fibre with a unique irreducible component through its
selected point. -/

