/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.OpenImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 65.10.2: let `S` be a scheme, let `U` be a scheme over `S`, and let `P` be a
pre-relation on `U` whose projections `P.t` and `P.s` form an equivalence relation and
are surjective, flat, and locally of finite presentation. Let `g : U' ⟶ U` be flat and
locally of finite presentation, and write `R'` for the restriction `P.pullback g`. Then
the induced map of fppf quotient sheaves `U'/R' ⟶ U/R`, namely
`P.pullbackQuotientMap (Scheme.fppfTopology.over S) g`, is representable and an open
immersion. -/

