/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of canonical polynomial presentations

This file constructs the comparison between the inverse image of a canonical polynomial
presentation and the canonical polynomial presentation of the inverse-image ring map.  It is the
commutative-ring data layer used by inverse-image comparisons of conormal objects and cotangent
complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Sheaf
open SheafOfModules.RingedSite.InverseImage

noncomputable section

universe u

namespace SheafOfModules
namespace RingedSite
namespace NaiveCotangent
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [HasWeakSheafify K CommRingCat.{u}]
variable [∀ P : Cᵒᵖ ⥤ CommRingCat.{u}, F.op.HasLeftKanExtension P]
variable {O₁ O₂ : Sheaf J CommRingCat.{u}}

/-- The inverse-image morphism of commutative ring sheaves. -/
abbrev inverseImageMap (f : O₁ ⟶ O₂) :
    (ringPullback (J := J) (K := K) F).obj O₁ ⟶
      (ringPullback (J := J) (K := K) F).obj O₂ :=
  (ringPullback (J := J) (K := K) F).map f

/-- The pulled-back ring map, bundled as an algebra object over the pulled-back source. -/
abbrev inverseImageUnder (f : O₁ ⟶ O₂) :
    Under ((ringPullback (J := J) (K := K) F).obj O₁) :=
  Under.mk (inverseImageMap (J := J) (K := K) F f)

namespace Presentation
namespace InverseImage
/-- The map on generators used to transpose the pulled canonical polynomial presentation. -/
noncomputable def generatorAdjoint (f : O₁ ⟶ O₂) :
    FreeAlgebra.Presentation.generators (Under.mk f) ⟶
      (sheafForget J).obj
        ((F.sheafPushforwardContinuous CommRingCat.{u} J K).obj
          (FreeAlgebra.Presentation.underlying
            ((ringPullback (J := J) (K := K) F).obj O₁)
            (inverseImageUnder (J := J) (K := K) F f))) :=
  (sheafForget J).map (ringUnit (J := J) (K := K) F O₂) ≫
    (F.sheafPushforwardContinuous (Type u) J K).map
      (FreeAlgebra.Presentation.generator
        ((ringPullback (J := J) (K := K) F).obj O₁)
        (inverseImageUnder (J := J) (K := K) F f))

/-- The adjoint-side map from the original canonical polynomial presentation to the pushforward
of the canonical presentation of the pulled-back ring map. -/
noncomputable def adjoint (f : O₁ ⟶ O₂) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk f) ⟶
      (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj
        (FreeAlgebra.Presentation.underlying
          ((ringPullback (J := J) (K := K) F).obj O₁)
          (inverseImageUnder (J := J) (K := K) F f)) :=
  (FreeAlgebra.evaluation
    (Under.mk
      (ringUnit (J := J) (K := K) F O₁ ≫
        (F.sheafPushforwardContinuous CommRingCat.{u} J K).map
          (FreeAlgebra.Presentation.base
            ((ringPullback (J := J) (K := K) F).obj O₁)
            (inverseImageUnder (J := J) (K := K) F f))))
    (FreeAlgebra.Presentation.generators (Under.mk f))
    (generatorAdjoint (J := J) (K := K) F f)).right

/-- The canonical comparison from the inverse image of the original polynomial presentation to
the canonical polynomial presentation of the inverse-image ring map. -/
@[stacks 08TM "polynomial-presentation comparison"]
noncomputable def comparison (f : O₁ ⟶ O₂) :
    (ringPullback (J := J) (K := K) F).obj
        (FreeAlgebra.Presentation.underlying O₁ (Under.mk f)) ⟶
      FreeAlgebra.Presentation.underlying
        ((ringPullback (J := J) (K := K) F).obj O₁)
        (inverseImageUnder (J := J) (K := K) F f) :=
  ((F.sheafAdjunctionContinuous CommRingCat.{u} J K).homEquiv _ _).symm
    (adjoint (J := J) (K := K) F f)

/-- The inverse-image generator map obtained by transporting the original bracket map
through inverse image of the underlying sheaves of sets. -/
private noncomputable def inverseGenerator [RepresentablyFlat F] (f : O₁ ⟶ O₂) :
    (sheafForget K).obj ((ringPullback (J := J) (K := K) F).obj O₂) ⟶
      (sheafForget K).obj ((ringPullback (J := J) (K := K) F).obj
        (FreeAlgebra.Presentation.underlying O₁ (Under.mk f))) :=
  ((Functor.sheafPullback.compSheafComposeIso F (CategoryTheory.forget CommRingCat.{u}) J K).app O₂).hom ≫
    (F.sheafPullback (Type u) J K).map
      (FreeAlgebra.Presentation.generator O₁ (Under.mk f)) ≫
    ((Functor.sheafPullback.compSheafComposeIso F (CategoryTheory.forget CommRingCat.{u}) J K).app
      (FreeAlgebra.Presentation.underlying O₁ (Under.mk f))).inv

/-- The reverse polynomial comparison evaluates brackets at the inverse image of the original
bracket inclusion, with coefficients given by the pulled-back base map. -/
@[no_expose] noncomputable def comparisonInv [RepresentablyFlat F] (f : O₁ ⟶ O₂) :
    FreeAlgebra.Presentation.underlying
        ((ringPullback (J := J) (K := K) F).obj O₁)
        (inverseImageUnder (J := J) (K := K) F f) ⟶
      (ringPullback (J := J) (K := K) F).obj
        (FreeAlgebra.Presentation.underlying O₁ (Under.mk f)) :=
  (FreeAlgebra.evaluation
    (Under.mk ((ringPullback (J := J) (K := K) F).map
      (FreeAlgebra.Presentation.base O₁ (Under.mk f))))
    (FreeAlgebra.Presentation.generators (inverseImageUnder (J := J) (K := K) F f))
    (inverseGenerator (J := J) (K := K) F f)).right

/-- Transposing the presentation comparison recovers its explicit adjoint-side map. -/
@[simp]
theorem comparison_adj (f : O₁ ⟶ O₂) :
    (F.sheafAdjunctionContinuous CommRingCat.{u} J K).homEquiv _ _
        (comparison (J := J) (K := K) F f) =
      adjoint (J := J) (K := K) F f :=
  Equiv.apply_symm_apply _ _

end InverseImage
end Presentation
end NaiveCotangent
end RingedSite
end SheafOfModules
