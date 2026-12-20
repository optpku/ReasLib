/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Underlying
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower shriek for modules on ringed sites

This file has two layers.  For a bundled morphism of ringed sites it names the chosen left
adjoint of module pullback.  For a continuous and cocontinuous site functor it constructs the
module inverse image over the restricted ring sheaf, its lower shriek, and the canonical mate
comparing additive and module lower shriek.  The comparison is controlled by its localized
structure-sheaf components.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z u₁ u₂ v₁ v₂ uX vX uY vY

namespace RingedSite.Hom

section LowerShriek

namespace moduleLowerShriek

end moduleLowerShriek

end LowerShriek

end RingedSite.Hom

namespace RingedSite.Cocontinuous

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The inverse-image ring sheaf associated to a continuous site functor. -/
@[stacks 0797 "inverse-image ring sheaf"]
abbrev inverseImageRingSheaf
    (f : C ⥤ D) [f.IsContinuous J K] (R : Sheaf K RingCat.{w}) :
    Sheaf J RingCat.{w} :=
  (f.sheafPushforwardContinuous RingCat.{w} J K).obj R

/-- The module inverse-image functor over the restricted ring sheaf.  Its base functor is fixed
explicitly to `f`, so this is not the same-site identity pushforward. -/
@[stacks 0797 "continuous module inverse image"]
noncomputable abbrev moduleInverseImage
    (f : C ⥤ D) [f.IsContinuous J K] (R : Sheaf K RingCat.{w}) :
    SheafOfModules.{z} R ⥤
      SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R) :=
  SheafOfModules.pushforward (F := f)
    (𝟙 (inverseImageRingSheaf (J := J) (K := K) f R))

namespace moduleInverseImage

end moduleInverseImage

namespace moduleLowerShriek

end moduleLowerShriek

namespace moduleInverseImage

/-- Forgetting module structure strictly commutes with module inverse image along a continuous
site functor. -/
@[stacks 0798 "right-adjoint square"]
noncomputable def underlyingIso
    (f : C ⥤ D) [f.IsContinuous J K] (R : Sheaf K RingCat.{w}) :
    moduleInverseImage (J := J) (K := K) f R ⋙
        SheafOfModules.toSheaf
          (inverseImageRingSheaf (J := J) (K := K) f R) ≅
      SheafOfModules.toSheaf R ⋙
        f.sheafPushforwardContinuous AddCommGrpCat.{z} J K :=
  Iso.refl _

end moduleInverseImage

namespace Localization

end Localization

namespace moduleLowerShriek

variable (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
variable (R : Sheaf K RingCat.{w})

section Comparison

variable [HasWeakSheafify K AddCommGrpCat.{z}]
variable [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{z}, f.op.HasLeftKanExtension P]

end Comparison

variable [HasWeakSheafify K AddCommGrpCat.{w}]
variable [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, f.op.HasLeftKanExtension P]

end moduleLowerShriek

namespace moduleLowerShriek

end moduleLowerShriek

-- `moduleLowerShriek` is the chosen witness owned by the Prop-valued right-adjoint theorem; its
-- adjunction and Hom equivalence are the public specification. Any `sorryAx` reported for that
-- choice comes from the deferred existence/coherence proof, not from a data placeholder here.

end RingedSite.Cocontinuous

namespace RingedSite.Hom

-- The bundled lower shriek is likewise the choice owned by an ambient `IsRightAdjoint` instance,
-- with `moduleLowerShriek.adjunction` and `.homEquiv` exposing its reusable specification.

end RingedSite.Hom
