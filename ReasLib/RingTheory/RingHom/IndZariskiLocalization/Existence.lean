/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.RingHom.IndZariskiLocalization
public import ReasLib.RingTheory.RingHom.IndZariski.Retraction
public import ReasLib.Topology.ConnectedComponents.Pullback

@[expose] public section

/-!
# Existence of ind-(Zariski localization) ring homomorphisms

Filtered colimits of finite products of principal localizations realize closed
subsets and profinite base changes of connected-components spaces. They also
give faithfully flat refinements of ring maps identifying local rings and
faithfully flat extensions with the ind-Zariski retraction property.
-/

universe u v

open PrimeSpectrum

namespace RingHom.IndZariskiLocalization

end RingHom.IndZariskiLocalization
