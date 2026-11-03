/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria

@[expose] public section

open AlgebraicGeometry CommRingCat CategoryTheory Limits

universe u

/- Lemma 33.8.3 (Tag 020J): any field-valued base change of an irreducible scheme over a
separably closed field is irreducible. -/

/- Equivalently, the structure morphism is geometrically irreducible. -/

