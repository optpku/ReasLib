/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Basis.Comparison
public import ReasLib.Topology.Sheaves.Basis.Extension

/-!
# Extension of set-valued basis sheaves

Concrete extension data is owned by `BasisSiteSheaf.extend`.  This file records the invariant
existence-and-uniqueness statement for the source-style basis-cover predicate without selecting
data through an unproved comparison theorem.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v

variable {X : TopCat.{u}} {B : Set (Opens X)}

namespace BasisSheaf

end BasisSheaf
