/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.Localization
public import ReasLib.RingTheory.Sequence.Regularity.Localization
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Imports for depth on the prime spectrum

This module re-exports module depth, regular sequences and their localization
setup, and the topology of the prime spectrum with its principal opens. It
also exports modules localized at primes and the construction of the quotient
of a prime localization by the extension of an ambient ideal.
-/

@[expose] public section

open scoped ENat

universe u v

namespace Ideal

end Ideal

namespace Module

end Module
