/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupScheme.Separation

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open MonoidalCategory MonObj

universe u

/- Lemma 39.6.1 (1): The structure morphism of a group scheme is separated if and only if
its identity section is a closed immersion. -/

/- Lemma 39.6.1 (2): The structure morphism of a group scheme is quasi-separated if and only if
its identity section is quasi-compact. -/

