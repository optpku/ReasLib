/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Unramified
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

open AlgebraicGeometry
open AlgebraicGeometry.Scheme

/- Lemma 39.3.5: An unramified pre-relation whose relation on every algebraically closed
field-valued point is an equivalence relation, and whose explicit identity, inverse, and
composition morphisms satisfy the endpoint equations, is an internal equivalence relation. -/

