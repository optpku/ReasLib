/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Topology.Sheaf.Subset.Closed
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Adjunction
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Pointed.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# The pointed closed-support adjunction

The canonical adjunction and its inverse maps are owned by
`TopCat.Sheaf.ClosedSubset.SectionsWithSupport` in `ClosedSubset.Adjunction`.
The names below are thin specializations at `C := Pointed`; in particular the pointed functor
is definitionally the generic closed-support functor. Isomorphism instances come from that generic construction; the right-adjoint instance bridges
the pointed functor definition to its generic specialization. Only pointed exactness is specific
to this module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

variable {X : TopCat.{u}} {Z : Set X}

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

end
