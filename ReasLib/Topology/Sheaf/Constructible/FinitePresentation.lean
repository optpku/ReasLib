/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Subset
public import ReasLib.Topology.Sheaf.InverseLimit.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructible embeddings of finitely presented sheaves

This file turns a finite compact-open presentation on a spectral space into a finite
constructible stratification target. The presentation hypothesis is the generic
finite-coequalizer property, so downstream users do not depend on a particular choice of
lower-shriek generators.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.CompactOpenPresentation

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

end TopCat.Sheaf.CompactOpenPresentation
