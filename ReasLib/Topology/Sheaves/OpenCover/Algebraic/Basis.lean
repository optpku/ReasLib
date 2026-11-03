/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Algebraic.Instances
public import ReasLib.Topology.Opens.SectionComparison
public import ReasLib.Topology.Sheaves.OpenCover.Basis
public import ReasLib.Topology.Sheaves.Basis.Comparison

/-!
# Algebraic gluing data on a subordinate basis

This module provides the basis-site sheaf attached to a `C`-valued open-family gluing datum when
`C` admits an algebraic forgetful functor to `Type`. The gluing datum itself is owned by
`TopCat.Sheaf.OpenCover.Gluing`; the cover hypothesis is used only to make the subordinate opens
a basis and to prove the resulting presheaf is a sheaf.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

universe u v w

namespace TopCat.Sheaf.OpenCover.Gluing

variable {X : TopCat.{u}} {C : Type v} [Category.{u} C]
variable {ι : Type w} {U : ι → Opens X}

namespace BasisRealization

end BasisRealization

end TopCat.Sheaf.OpenCover.Gluing
