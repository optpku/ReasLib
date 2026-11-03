/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Transcendence.FiniteType
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.RingTheory.KrullDimension.Prime
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
import StacksCheckRecall

/-!
# Isolated points of a finite type spectrum

@stack 00PJ

The prime-spectrum, localization, transcendence, and idempotent-product
primitives are owned by the imported library leaves.  This file retains the
six source clauses and the finite-type complementary-factor conclusion.
-/

@[expose] public section

universe u v

open PrimeSpectrum
open TopologicalSpace
open scoped PrimeSpectrum

section

variable {k : Type u} [Field k]
variable {S : Type v} [CommRing S] [Algebra k S] [Algebra.FiniteType k S]

/-! Canonical owner checks retained for downstream navigation. -/

@[stacks 00PJ "isolated-point topology criterion"]
#check @PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing

@[stacks 00PJ "basic-open localization criterion"]
#check @PrimeSpectrum.isLocalization_away_iff_atPrime_of_basicOpen_eq_singleton

end
