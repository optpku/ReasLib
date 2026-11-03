/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Quotient

@[expose] public section

universe u v

/- Lemma 42.68.27 (1): if `φ` and `ψ` are injective endomorphisms of a finite
dimension-one module over a Noetherian local ring and their composite ranges agree, then the
quotient by `range (φ.comp ψ)` has finite length. -/

/- Lemma 42.68.27 (2): under the same hypotheses, the quotient equipped with the maps induced
by `φ` and `ψ` is an acyclic two-periodic endomorphism complex. When `φ` and `ψ` commute,
the equality of composite ranges follows by applying `LinearMap.range` to that equality. -/

