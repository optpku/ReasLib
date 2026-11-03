/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import ReasLib.RingTheory.LocalRing.FiniteType.Semilocal
public import ReasLib.RingTheory.Spectrum.Maximal.Over
import StacksCheckRecall

/-!
# Finite-type extensions of one-dimensional local domains

@stack 02MM
-/

@[expose] public section

-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

open scoped BigOperators
open IsLocalRing

universe u v

section

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Algebra A B]
variable [IsLocalRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [Algebra.FiniteType A B]
variable [Algebra (FractionRing A) (FractionRing B)]
variable [IsScalarTower A (FractionRing A) (FractionRing B)]
variable [FiniteDimensional (FractionRing A) (FractionRing B)]

-- Semantic search note: `lean_leansearch` only surfaced the canonical owner `Ring.ordFrac`; the
-- source-facing closed-fiber formulation was then verified directly against the local
-- `Ideal.primesOver`/`LiesOver` API and the Stacks source proof.
/-- The maximal ideals of `B` lying over the closed point of `Spec A`. -/
abbrev ClosedFiberMaximalSpectrum
    (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] :=
  MaximalSpectrum.over (maximalIdeal A) B

#print axioms ClosedFiberMaximalSpectrum

/- Domain-style sampling:
- primary domain: one-dimensional Noetherian local domains, local orders of vanishing, and the
  residue-field-degree weighted sum over maximal localizations of a finite-type algebra with finite
  fraction-field extension;
- sampled owner declarations:
  `MaximalSpectrum.finite_of_finiteType_fractionRing`,
  `Ring.ordFrac`,
  `Ring.ordFrac_eq_ord`,
  `ordFrac_norm_eq_sum_residueFieldDegree_mul_local_ordFrac`,
  `Module.Finite`;
- best owner abstraction: `Ring.ordFrac` is the canonical valuation owner, and
  `ordFrac_norm_eq_sum_residueFieldDegree_mul_local_ordFrac` is the chapter owner for the weighted
  maximal-spectrum sum, while
  `MaximalSpectrum.finite_of_finiteType_fractionRing` is the owner for the
  semilocality conclusion; this file should expose only the source-facing ring-level
  reformulations in terms of `Ring.ord`, not a parallel public owner for that sum;
- source/core/bridge triage:
  `source-facing`: the semilocality conclusion for `B`, together with the textbook inequality and
    equality criterion for the weighted sum of local orders of an element `x : A`;
  `core/canonical`: `Ring.ordFrac`, `Module.finrank`, and the chapter theorem
    `ordFrac_norm_eq_sum_residueFieldDegree_mul_local_ordFrac`, together with the semilocality
    owner `MaximalSpectrum.finite_of_finiteType_fractionRing`;
  `bridge/view`: `Ring.ordFrac_eq_ord` translates the fraction-field owner to the ring-level local
    orders that appear in the source statement;
- primitive data: the algebra tower and the chosen element `x : A`;
- derived API: finiteness of `MaximalSpectrum B`, the induced residue-field extensions, and the
  canonical weighted closed-fiber sum.
-/

/- Stacks Lemma 10.124.1 (1), tag `02MM`: `B` is semilocal. This is exactly the shared
`MaximalSpectrum.finite_of_finiteType_fractionRing` owner. -/

-- Proof sketch: let `B'` be the integral closure of `A` in `B`, choose the finite intermediate
-- `A`-subalgebra `C ⊂ B'` supplied by Lemma `10.123.14`, and apply Lemma `10.121.8` to `C`. The
-- localizations of `C` at the primes lying under the closed-fiber maximal ideals of `B` agree with the
-- corresponding localizations of `B`, while the extra maximal ideals of `C` contribute a
-- nonnegative remainder term, giving the inequality. The source fixes a nonzero
-- `x ∈ maximalIdeal A`, and the public statement keeps those hypotheses explicit.

-- Proof sketch: the inequality above comes from the finite intermediate subalgebra `C`. Equality
-- holds exactly when there are no extra maximal ideals of `C` beyond those coming from maximal
-- ideals of `B` in the closed fiber over `maximalIdeal A`; then `C → B` induces a bijection on
-- those maximal ideals and is an isomorphism after
-- localizing at each maximal ideal, forcing `B = C`, hence `B` is finite over `A`. Conversely, if
-- `A → B` is finite, the equality is exactly Lemma `10.121.8` applied to `B`. The source-facing
-- hypotheses are the primitive conditions `x ∈ maximalIdeal A` and `x ≠ 0`, rather than the
-- derived inequalities `0 < Ring.ord A x` and `Ring.ord A x < ⊤`.

end
