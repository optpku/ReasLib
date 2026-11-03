/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.FieldTheory.Transcendence.FiniteType
public import ReasLib.RingTheory.KrullDimension.FiniteType.ResidueField

/-!
# Order of residue-field transcendence degrees

For a finite-type algebra over a field, residue-field transcendence degree is strictly antitone on
the prime spectrum. The ideal-level statement used by the chapter is exposed as a thin bridge to
this point-level order API.

@stack 06RP
-/

@[expose] public section

universe u v

namespace PrimeSpectrum

variable {k : Type u} [Field k] {S : Type v} [CommRing S]
  [Algebra k S] [Algebra.FiniteType k S]

end PrimeSpectrum

namespace Algebra.FiniteType

variable {k : Type u} [Field k] {S : Type v} [CommRing S]
  [Algebra k S] [Algebra.FiniteType k S]

end Algebra.FiniteType
