/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek
import StacksCheckRecall

/-!
# Lemma 18.41.1

Compatibility facade for module lower shriek along a continuous and cocontinuous functor of
sites.  The reusable functor, adjunction, and Hom equivalence are owned by ReasLib.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₁ u₂ v₁ v₂ w z

namespace RingedSite.Cocontinuous

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
variable (R : Sheaf K RingCat.{w})

/- Lemma 18.41.1 (0797): module inverse image over `f⁻¹R` admits a left adjoint. -/

/- Lemma 18.41.1 (0797): `moduleLowerShriek f R` is the chosen left adjoint. -/

/- Lemma 18.41.1 (0797): the canonical lower-shriek/inverse-image adjunction. -/

end RingedSite.Cocontinuous
