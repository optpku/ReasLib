/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of naive cotangent complexes on topological spaces

The construction is owned for continuous functors of sites. This file gives the opens-site
specialization for a continuous map of topological spaces.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace TopCat.Sheaf.NaiveCotangent.InverseImage

variable {X Y : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}

end TopCat.Sheaf.NaiveCotangent.InverseImage
