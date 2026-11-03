/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Vanishing
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of pushforwards of injective module sheaves

Pushforwards of injective module sheaves are Cech-acyclic, hence their underlying additive sheaves
have vanishing positive cohomology on every open subset.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCohomology

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleCohomology

