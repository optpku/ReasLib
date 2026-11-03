/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Chevalley
public import ReasLib.RingTheory.Jacobson.FiniteType
public import ReasLib.RingTheory.NoetherNormalization
public import ReasLib.RingTheory.KrullDimension.FiniteType.FractionRing
public import ReasLib.RingTheory.RegularLocalRing.Domain
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.62.2 (Theorems) (1): Chevalley's theorem: a finite-presentation ring map
sends constructible sets in Spec S to constructible sets in Spec R. -/
@[stacks 0FWL] #check
  (PrimeSpectrum.isConstructible_comap_image_of_finitePresentation :
    ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S},
      f.FinitePresentation →
        ∀ {s : Set (PrimeSpectrum S)}, Topology.IsConstructible s →
          Topology.IsConstructible (PrimeSpectrum.comap f '' s))

/- Exercise 111.62.2 (Theorems) (2): algebraic Hilbert Nullstellensatz: a finite-type algebra
over a Jacobson ring is Jacobson. -/

/- Exercise 111.62.2 (Theorems) (3): the Krull dimension of a finite-type domain over a
field equals the transcendence degree of its fraction field. -/

/- Exercise 111.62.2 (Theorems) (4): Noether normalization: a nontrivial finite-type algebra
over a field is finite over an injective polynomial subalgebra. -/

/- Exercise 111.62.2 (Theorems) (5): a regular local ring is an integral domain. -/

