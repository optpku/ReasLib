/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Bijective
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.ZariskisMainTheorem
public import ReasLib.RingTheory.QuasiFinite.FiniteType
import StacksCheckRecall

/-!
# The algebraic Zariski main theorem

@stack 00QB

The pointwise finite-localization construction is owned by the algebraic
Zariski main theorem and the localization charts in the imported library.
This file keeps the three source-facing conclusions for the integral closure.
-/

@[expose] public section

universe u v

open Topology

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S] [Algebra.QuasiFinite R S]

/-! Canonical owners for the three source views. -/

#check @Algebra.ZariskisMainProperty
#check @Algebra.ZariskisMainProperty.of_finiteType
#check @Algebra.ZariskisMainProperty.exists_fg_and_exists_notMem_and_awayMap_bijective
#check @Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective
#check @PrimeSpectrum.localization_away_isOpenEmbedding

end

end
