/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage.Underlying
public import ReasLib.Topology.Sheaf.HigherDirectImage.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology-presheaf model of higher direct images

This file combines the underlying-additive comparison for module higher direct images with the
canonical sheafification model for higher direct images of additive sheaves.  The module-valued
and additive comparisons remain separate owners; this leaf is their ringed-space specialization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.Presheaf

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage.Presheaf
