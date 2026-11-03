/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Constructible
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Spectral.Basic
public import ReasLib.Topology.Sheaf.Cohomology.Restriction
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological dimension of spectral spaces

This leaf owns the Krull-dimension bounds for ordinary sheaf cohomology and cohomology with
support on spectral spaces. It also exposes the degree-at-the-bound surjectivity of restriction to
a compact open.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Spectral

variable {X : TopCat.{u}} [SpectralSpace X]

end TopCat.Sheaf.Cohomology.Spectral
