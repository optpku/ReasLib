/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Local cohomology and Artinian modules

This module re-exports local cohomology defined by direct limits of Ext modules,
the theory of Artinian rings and modules, and the maximal ideal of a local ring.
The Artinian module results describe stabilization of descending chains of submodules,
and the maximal ideal is defined as the ideal of nonunits.
-/

@[expose] public section

noncomputable section

universe u

namespace localCohomology

end localCohomology
