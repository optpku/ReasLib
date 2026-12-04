/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChainConditions
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Bidual
public import ReasLib.RingTheory.Completion.LocalRing
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Ingredients for Matlis duality

This module brings together the categories of Artinian and Noetherian modules, injective
hulls, and complete local rings. It also re-exports the closed monoidal structure on
modules and the natural evaluation map into the bidual for a right internal Hom.
Together these provide the setting for dualizing into an injective hull of the residue
field of a complete Noetherian local ring.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite

namespace LinearMap.IsInjectiveHull

variable (R E : Type u) [CommRing R] [IsNoetherianRing R] [IsCompleteLocalRing R]
  [AddCommGroup E] [Module R E] [Module.Injective R E]
  {ι : IsLocalRing.ResidueField R →ₗ[R] E} (hι : ι.IsInjectiveHull)

include hι

end LinearMap.IsInjectiveHull
