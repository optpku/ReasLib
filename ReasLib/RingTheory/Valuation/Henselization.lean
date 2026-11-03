/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Henselization
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Valuation.Extension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Henselizations of valuation rings

@stack 0ASK

This leaf owns the valuation-ring instances and weakly-unramified maps in a
henselization tower.  The henselization objects remain the primitive inputs;
the domain, valuation-ring, extension, and value-group statements are named
derived API.
-/

universe u

open IsExtensionOfValuationRings

namespace ValuationRing.Henselization

-- Proof strategy: use the filtered-colimit presentation of a henselization by
-- pointed etale neighborhoods.  Select the local branch over the closed point,
-- apply the etale-branch domain theorem stagewise, and use stability of domains
-- under the injective filtered transition maps.

-- Proof strategy: present `Ah` as the directed colimit of its local etale
-- branches, use `Algebra.Etale.localizationAtPrime_valuationRing` at every
-- stage, and apply the directed-colimit valuation-ring owner.

-- Proof strategy: `IsHenselizationOf` supplies locality; faithful flatness of
-- the henselization map supplies injectivity.  Package these as the two fields
-- of `IsExtensionOfValuationRings`.

-- Proof strategy: injectivity of the value-group map is automatic.  Represent
-- a target value by an element of `FractionRing Ah`, descend its numerator and
-- denominator to one pointed etale stage of the henselization, and use the
-- stagewise etale weak-unramified theorem to obtain a source value preimage.

end ValuationRing.Henselization

namespace ValuationRing.StrictHenselization

-- Proof strategy: use the strict-henselization filtered-colimit presentation by
-- pointed etale neighborhoods and the stagewise etale branch domain theorem,
-- then pass domainhood through the directed colimit.

-- Proof strategy: every pointed etale branch is a valuation ring; combine the
-- strict-henselization colimit presentation with the directed-colimit
-- valuation-ring theorem.

-- Proof strategy: use the local-map field of `IsStrictHenselizationOf` and
-- injectivity of its faithfully flat algebra map, then construct the extension
-- class.

-- Proof strategy: reduce to surjectivity of the value-group map, descend a
-- representative target fraction to a pointed etale stage of the strict
-- henselization, and apply etale weak unramifiedness at that stage.

-- Proof strategy: apply `ValuationRing.Henselization.weaklyUnramified` to
-- `A → Ah` and `ValuationRing.StrictHenselization.weaklyUnramified` to
-- `Ah → Ash`, then pair the two propositions.

end ValuationRing.StrictHenselization
