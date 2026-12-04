/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Tor.Notation
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Module
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Noetherian
public import ReasLib.CategoryTheory.Abelian.Projective.Resolution.ExtClass

/-!
# Homological tools for module projective resolutions

This module brings together Ext and Tor for modules, the extension classes associated
to the images of differentials in projective resolutions, and the derived-category
criteria for pseudo-coherence. Its local Ext instance selects the universe of the base
ring for the category of modules over a commutative ring.
-/

@[expose] public section

noncomputable section

universe u

namespace CategoryTheory.ProjectiveResolution

open Abelian

variable {R : Type u} [CommRing R]
variable {M M' : ModuleCat.{u} R} (α : M ⟶ M')
variable (P : ProjectiveResolution M) (P' : ProjectiveResolution M') (e : ℕ)

-- Local instance justification (search instability): elaborating the repeated Ext conditions times out before finding mathlib's canonical small ModuleCat Ext instance.
local instance moduleCatHasExt : HasExt.{u} (ModuleCat.{u} R) :=
  instHasExtModuleCatOfSmall R

end CategoryTheory.ProjectiveResolution
