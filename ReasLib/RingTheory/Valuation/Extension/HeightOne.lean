/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import ReasLib.RingTheory.DiscreteValuationRing.Characterization
public import ReasLib.RingTheory.Normal.Ring
public import ReasLib.RingTheory.Valuation.Extension
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Weakly unramified height-one branches

This leaf owns the localized height-one branch predicate and the resulting descent of powers up
to units along flat local maps of Noetherian normal domains.

@stack 0ASI
-/

open Ideal IsLocalRing

universe u v

namespace HeightOneLocalization

-- Proof strategy: localize normality and Noetherianity at `p`, identify the
-- localized Krull dimension with `p.asIdeal.height = 1`, and apply the canonical
-- one-dimensional Noetherian normal local-domain characterization of DVRs.

/-- The canonical localization algebra attached to a height-one branch lying over a height-one
prime. It remains a named non-instance to avoid competing localization actions. -/
@[implicit_reducible, stacks 0ASI "canonical algebra on a height-one localization branch"]
noncomputable def algebra
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (p : { p : PrimeSpectrum A // p.asIdeal.height = 1 })
    (q : { q : PrimeSpectrum B // q.asIdeal.height = 1 })
    (hq : q.1.asIdeal.LiesOver p.1.asIdeal) :
    Algebra (Localization.AtPrime p.1.asIdeal) (Localization.AtPrime q.1.asIdeal) :=
  letI : q.1.asIdeal.LiesOver p.1.asIdeal := hq
  Localization.AtPrime.algebraOfLiesOver p.1.asIdeal q.1.asIdeal

-- Proof strategy: install the two DVR structures and `algebra p q hq`.
-- Localization of the flat map gives injectivity between the localized domains,
-- while the lying-over equality identifies maximal ideals and proves locality;
-- package these two facts as `IsExtensionOfValuationRings`.

namespace HasWeaklyUnramifiedBranches

-- Proof strategy: unfold `HasWeaklyUnramifiedBranches` at `p` and return the
-- resulting branch, lying-over proof, and weak-unramified witness.

end HasWeaklyUnramifiedBranches

-- Proof strategy: factor the divisor of `f` over the finite height-one support
-- of the normal Noetherian domain `A`.  For each height-one prime choose the
-- branch supplied by `hbranch`; weak unramifiedness identifies the two DVR
-- value groups, so the target `n`-th-power equation makes every source order
-- divisible by `n`.  Assemble the divided divisor into a principal ideal using
-- flat descent, choose its generator `g`, and use locality to show
-- `f / g ^ n` is a unit.

end HeightOneLocalization

end
