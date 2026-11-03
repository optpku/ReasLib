/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Regular
public import ReasLib.RingTheory.CohenMacaulay.Module.AssociatedPrime
public import ReasLib.RingTheory.KrullDimension.FiniteType.FractionRing
public import ReasLib.RingTheory.Spectrum.Prime.Chevalley
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.58.2 (Theorems) (1): a regular ring is Cohen–Macaulay. -/

/- Exercise 111.58.2 (Theorems) (2): an associated prime of a Cohen–Macaulay module has
the full support dimension. -/

/- Exercise 111.58.2 (Theorems) (3): the Krull dimension of a finite-type domain over a
field equals the transcendence degree of its fraction field. -/

/- Exercise 111.58.2 (Theorems) (4): Chevalley's theorem: a finite-presentation ring map
sends constructible sets in Spec S to constructible sets in Spec R. -/
@[stacks 0D5H] #check
  (PrimeSpectrum.isConstructible_comap_image_of_finitePresentation :
    ∀ {R : Type u} {S : Type v} [CommRing R] [CommRing S] {f : R →+* S},
      f.FinitePresentation →
        ∀ {s : Set (PrimeSpectrum S)}, Topology.IsConstructible s →
          Topology.IsConstructible (PrimeSpectrum.comap f '' s))
