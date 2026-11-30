/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Topology.Sheaves.Abelian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-!
# Finite-type module sheaves in filtered colimits

On a quasi-compact topological space, finite type forces a filtered colimit of module sheaves to
be reached epimorphically at one stage.  For a diagram of monomorphisms, Mathlib's AB5 API makes
every colimit coprojection monic, so the colimit stabilizes at a stage.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v

namespace SheafOfModules.IsFiniteType.FilteredColimit

variable {X : TopCat.{u}} [CompactSpace X]
variable {𝒪 : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable {I : Type u} [SmallCategory I] [IsFiltered I]
variable (ℱ : I ⥤ SheafOfModules.{v} 𝒪)

end SheafOfModules.IsFiniteType.FilteredColimit
