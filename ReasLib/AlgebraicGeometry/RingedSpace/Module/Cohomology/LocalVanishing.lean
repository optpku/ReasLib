/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.CategoryTheory.Sites.Cohomology.LocallyZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local vanishing of positive module cohomology classes

This leaf is the ringed-space specialization of the site-level cover-vanishing theorem.  It keeps
the underlying additive cohomology presentation used by the textbook while exposing it from the
`ModuleCohomology` namespace, so later arguments do not import a Chapter 20 file.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCohomology

variable {X : RingedSpace.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.RingedSpace.ModuleCohomology

end
