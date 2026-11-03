/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.FinitePresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 70.7.1 (1): every algebraic space of finite presentation over the limit
descends to an algebraic space of finite presentation over some stage, up to
isomorphism over the limit. -/

/- Lemma 70.7.1 (2): a morphism between the limit pullbacks of two algebraic
spaces of finite presentation over one stage descends to a morphism over some
later stage. -/

/- Lemma 70.7.1 (3): two morphisms between algebraic spaces of finite presentation
over one stage that agree after pullback to the limit agree after pullback to
some later stage. -/

