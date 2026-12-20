/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset
public import ReasLib.Topology.Category.TopCat.Subset

/-!
# Module sheaves on subspaces

This module owns restriction and direct image for module sheaves along the canonical inclusion of
an arbitrary subset. Closed-support constructions belong to the closed-subset layer built on top
of this file.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u v

namespace SheafOfModules.Subset

variable {X : TopCat.{u}} (𝒪 : X.Sheaf RingCat.{u}) (Z : Set X)

/-- The inclusion of a subspace into its ambient topological space. -/
abbrev inclusion (Z : Set X) : TopCat.subsetSpace Z ⟶ X :=
  TopCat.subsetInclusion Z

/-- The restriction of a sheaf of rings to a subspace. -/
abbrev ringSheaf : (TopCat.subsetSpace Z).Sheaf RingCat.{u} :=
  (TopCat.Sheaf.pullback RingCat.{u} (inclusion Z)).obj 𝒪

/-- The category of modules over the restriction of `𝒪` to a subspace. -/
abbrev Modules :=
  SheafOfModules (ringSheaf 𝒪 Z)

/-- The canonical map from `𝒪` to the direct image of its restriction to a subspace. -/
abbrev structureSheafHom :
    𝒪 ⟶ (TopCat.Sheaf.pushforward RingCat.{u} (inclusion Z)).obj (ringSheaf 𝒪 Z) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} (inclusion Z)).unit.app 𝒪

/-- Restriction of module sheaves to a subspace. -/
abbrev pullback :
    SheafOfModules.{u} (OpenSubset.Restriction.onSite 𝒪) ⥤
      SheafOfModules.{u} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)) := by
  letI := SheafOfModules.SiteSized.pushforwardIsRightAdjoint (F := Opens.map (inclusion Z))
    (S := OpenSubset.Restriction.onSite 𝒪)
    (R := OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)) (structureSheafHom 𝒪 Z)
  exact SheafOfModules.pullback.{u} (F := Opens.map (inclusion Z))
    (S := OpenSubset.Restriction.onSite 𝒪)
    (R := OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)) (structureSheafHom 𝒪 Z)

/-- Direct image of module sheaves from a subspace. -/
noncomputable abbrev pushforward :
    SheafOfModules.{v} (OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)) ⥤
      SheafOfModules.{v} (OpenSubset.Restriction.onSite 𝒪) :=
  SheafOfModules.pushforward.{v} (F := Opens.map (inclusion Z))
    (S := OpenSubset.Restriction.onSite 𝒪)
    (R := OpenSubset.Restriction.onSite (ringSheaf 𝒪 Z)) (structureSheafHom 𝒪 Z)

end SheafOfModules.Subset
