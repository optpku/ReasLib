/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Simplicial component sites and injective objects

This module re-exports the inclusion of the open site at a fixed simplicial degree into
the diagram-open site. It also re-exports results on preservation of injective objects,
including that a right adjoint preserves injectives when its left adjoint preserves
monomorphisms.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

end CategoryTheory.SimplicialObject
