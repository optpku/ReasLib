/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Gorenstein.Local
public import ReasLib.RingTheory.LocalCohomology.Cutoff
public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.FinitenessCriterion


/-!
# Local cohomology and Gorenstein local rings

This module re-exports Gorenstein local rings, defined by Noetherianity and finite
self-injective dimension, together with the local cohomology cutoff for finite modules.
The public imports also provide the finiteness and annihilator theory for modules
supported on a closed subset of the prime spectrum.
-/

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

namespace Module.LocalCohomology

end Module.LocalCohomology
