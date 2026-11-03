/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.OpenCover.Basic
public import ReasLib.Topology.Opens.SectionComparison
public import ReasLib.Topology.Sheaves.OpenCover.Gluing
public import ReasLib.Topology.Sheaves.Basis.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.OpensLeCover

/-!
# Basis presheaves from open-family gluing data

This module constructs the presheaf on opens subordinate to an indexed open family from
arbitrary `C`-valued local sheaves and their overlap identifications.  It is independent of any
algebraic forgetful functor and does not require the family to cover the ambient space; the cover
hypothesis is only needed when applying basis sheaf and descent results.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open TopologicalSpace.Opens
open TopCat.Presheaf.SheafCondition
open TopCat.Opens.Subspace TopCat.Opens.Subspace.Section

noncomputable section

universe u v w

namespace TopCat.Sheaf.OpenCover

variable {X : TopCat.{u}}
variable {C : Type v} [Category.{u} C]
variable {ι : Type w} {U : ι → Opens X}

namespace Gluing

end Gluing

end TopCat.Sheaf.OpenCover
