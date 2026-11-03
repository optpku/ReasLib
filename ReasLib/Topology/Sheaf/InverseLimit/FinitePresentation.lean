/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Presentation
public import ReasLib.Topology.Sheaves.InverseLimit.PullbackSections
public import ReasLib.Topology.Spectral.FinitePresentation
public import ReasLib.Topology.Spectral.Limit.CompactOpens
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentations of sheaves on spectral spaces

This file connects finite presentations by compact-open sheaf generators with finite stages of a
spectral inverse-limit presentation. The presentation property is expressed through the generic
site-level finite-coequalizer API; finite lower-shriek constant fibres are recovered by expanding
them into finite coproducts of representable generators.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped TopCat

noncomputable section

universe u

namespace TopCat.Sheaf.CompactOpenPresentation

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

end TopCat.Sheaf.CompactOpenPresentation
