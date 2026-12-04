/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Contraction.Functor
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Sheaf theory for contraction functors

This module reexports the contraction functor setup on locally Noetherian
test schemes together with sheaves on Grothendieck sites. The sheaf
condition asks that compatible local sections glue uniquely along covers.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.StandardTopology

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ContractionSituation

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]

end AlgebraicGeometry.AlgebraicSpace.ContractionSituation
