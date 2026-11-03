/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RepresentationTheory.IntegerCharacter
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TorsorProjection
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank

/-! # Character twists on the small étale site -/

@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory Opposite SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

variable {W U : AlgebraicSpace S} {G : Type u} [Group G] [Finite G]

variable (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ] 
variable (χ : G →* ℤˣ) (F : Sheaf (smallEtaleTopology U) AddCommGrpCat.{u + 1})

end AlgebraicGeometry.AlgebraicSpace
