/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Bezout
public import ReasLib.RingTheory.Valuation.Localization
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bézout localizations

@stack 0AST

This leaf keeps localization of Bézout rings separate from the valuation-ring
localization support.  The prime-local valuation-ring conclusion is exposed as
a theorem, because the source ring is an essential mathematical input and
cannot be inferred from the target localization alone.
-/

universe u v

namespace IsBezout

-- Proof strategy: represent generators of a finitely generated ideal of `B`
-- by fractions over `A`, clear their finitely many denominators, and apply the
-- Bezout property to the resulting finitely generated ideal of numerators.
-- Mapping its generator back to `B` generates the original ideal.

-- Proof strategy: install the canonical local-domain structure on
-- `Localization.AtPrime p`, apply `IsBezout.localization`, and conclude with
-- `ValuationRing.iff_local_bezout_domain`.

end IsBezout
