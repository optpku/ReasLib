/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.Algebra.Category.ModuleCat.ProjectiveResolution.Uniformity
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension

/-!
# Adic completion and local-cohomological dimension

This module re-exports ideal-adic completion and the dimension of a finitely
generated ideal defined by vanishing of local cohomology on the ring. It also
exposes the Ext, Tor, and projective-resolution tools grouped in
`ModuleCat.ProjectiveResolution.Uniformity`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace Ideal.LocalCohomology

end Ideal.LocalCohomology
