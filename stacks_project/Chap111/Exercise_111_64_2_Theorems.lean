/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.KrullDimension.Artinian
public import ReasLib.RingTheory.Ideal.GoingDown
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Polynomial
public import ReasLib.RingTheory.KrullDimension.FiniteType.DimensionFormula
public import ReasLib.RingTheory.Completion.FaithfullyFlat
public import ReasLib.Algebra.Module.MatlisDuality.Artinian
import StacksCheckRecall

@[expose] public section

universe u v w

open IsLocalRing

/- Exercise 111.64.2 (Theorems) (1): a commutative ring is Artinian iff it is Noetherian of
Krull dimension at most 0. -/
@[stacks 0GRU] #check
  (Ring.KrullDimension.isArtinianRing_iff_isNoetherianRing_krullDimLE_zero :
    ∀ {R : Type u} [CommRing R],
      IsArtinianRing R ↔ IsNoetherianRing R ∧ Ring.KrullDimLE 0 R)

/- Exercise 111.64.2 (Theorems) (2): a flat algebra satisfies going down for prime ideals. -/
@[stacks 0GRU] #check
  (Algebra.HasGoingDown.of_flatModule :
    ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
      [Module.Flat R S], Algebra.HasGoingDown R S)

/- Exercise 111.64.2 (Theorems) (3): for a Noetherian local ring, the Hilbert–Samuel χ-polynomial
eventually equals the lengths of M / m^{n+1} M. -/

/- Exercise 111.64.2 (Theorems) (4): the dimension formula for an injective finite-type map of
domains over a universally catenary Noetherian ring. -/

/- Exercise 111.64.2 (Theorems) (5): the maximal-ideal adic completion of a Noetherian local
ring is faithfully flat. -/

/- Exercise 111.64.2 (Theorems) (6): finite modules over an Artinian local ring are reflexive
relative to an injective hull of the residue field. -/

