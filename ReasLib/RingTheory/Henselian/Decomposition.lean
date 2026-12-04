/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.KrullDimension.Fiber.MinimalPrime

/-!
# Imports for decompositions over Henselian local rings

This module re-exports the theory of Henselian rings, including the lifting of
simple roots from the residue field of a Henselian local ring, and the basic
theory of étale algebras. It also brings together the algebra structures on
products, ideals lying over a given ideal, and the topology of prime spectra.
-/

@[expose] public section

universe u

open IsLocalRing Polynomial

namespace HenselianLocalRing

end HenselianLocalRing
