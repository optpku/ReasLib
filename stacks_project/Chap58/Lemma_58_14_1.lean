/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.DirectedLimit
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroup
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.FundamentalGroupLimit

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

/- Lemma 58.14.1 (1): for a directed inverse system of quasi-compact and quasi-separated
schemes with affine transitions and limit cone `c`, the canonical finite étale comparison
from the categorical colimit of the stage categories to the category of the limit
is an equivalence. -/

/- Lemma 58.14.1 (2): for eventually connected stages and a geometric point of the
limit, the canonical comparison from its étale fundamental group to the
inverse limit of the connected-tail stage groups is an isomorphism. -/

