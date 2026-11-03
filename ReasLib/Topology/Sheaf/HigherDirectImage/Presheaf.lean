/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
public import ReasLib.Topology.Sheaf.HigherDirectImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheafifying the cohomology presheaf of a higher direct image

The cohomology presheaf of a sheaf on `X`, pushed forward along `f : X ⟶ Y` and sheafified, is
canonically isomorphic to its higher direct image. This file owns that natural isomorphism before
passage to stalks; the un-sheafified presheaf is intentionally retained as a separate functor.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.HigherDirectImage.Presheaf

variable {X Y : TopCat.{u}}

end TopCat.Sheaf.HigherDirectImage.Presheaf
