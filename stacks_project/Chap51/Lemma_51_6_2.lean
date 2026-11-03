/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Sequential
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace

universe u

open CategoryTheory.ModuleCat.SupportedOn

/- Lemma 51.6.2: for a finite-dimensional Noetherian ring, a specialization-stable
subset `T` of the prime spectrum, and a sequential inverse system `F` of modules,
eventual vanishing of every localized point-term transition implies eventual
vanishing of the transition on supported local cohomology after `2 ^ dim(T)`
iterations of the stabilization function, with the empty-support dimension
normalized to zero. -/

