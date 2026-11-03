/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerStructureMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CharacterTwist
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift

/-!
# Integer character twists of modules

The canonical ring-presheaf map `ℤ̲ ⟶ 𝒪_U` extends scalars of the character sheaf
`ℤ̲(χ)` pointwise. Sheafifying its tensor with a universe-lifted module realizes
`F ⊗_ℤ ℤ̲(χ)` as a structure-sheaf module and preserves quasi-coherence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {W U : AlgebraicSpace S} {G : Type u} [Group G] [Finite G]
variable (ρ : G →* Aut W) (q : W ⟶ U) [IsFree ρ]  (χ : G →* ℤˣ)

end AlgebraicGeometry.AlgebraicSpace
