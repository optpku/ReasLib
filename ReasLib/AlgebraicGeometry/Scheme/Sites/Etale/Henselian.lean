/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.RingTheory.Henselian.StrictHenselian

/-!
# Étale sites and henselian local rings

This module re-exports the étale site, covering families, and sheaf
cohomology, together with the definition of a strictly henselian local
ring, a henselian local ring with separably closed residue field. It also
re-exports the basic libraries for complex numbers and formal power series.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
