/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.Between.Transfer
public import ReasLib.CategoryTheory.Functor.RightKanExtension.Transitivity
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction comparisons for truncated Kan extensions

This leaf compares chosen full coskeletons and skeletons with their restrictions to an
intermediate truncation level.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.Between

variable {C : Type u} [Category.{v} C]

namespace coskeleton.restriction

/-- The full coskeleton counit, restricted to an intermediate truncation level. -/
@[stacks 018B "restricted objectwise coskeleton counit"]
noncomputable def counit {n : ℕ} (U : SimplicialObject.Truncated C n)
    (m : ℕ) (h : n ≤ m) [U.HasCoskeleton] :
    (SimplexCategory.Truncated.incl n m h).op ⋙
        (SimplicialObject.truncation m).obj U.coskeleton ⟶ U :=
  (SimplexCategory.Truncated.inclusion n).op.rightKanExtensionCounit U

/-- The componentwise comparison between the intermediate coskeleton and the restricted full
coskeleton, expressed entirely in canonical limit coordinates. -/
@[stacks 018B "componentwise intermediate coskeleton comparison"]
noncomputable def appIso {n : ℕ} (U : SimplicialObject.Truncated C n)
    (m : ℕ) (h : n ≤ m) [U.HasPointwiseCoskeleton]
    (Y : (SimplexCategory.Truncated m)ᵒᵖ) :
    (Between.coskeleton U m h).obj Y ≅
      ((SimplicialObject.truncation m).obj U.coskeleton).obj Y :=
  Functor.RightKanExtension.objIsoLimit
      (SimplexCategory.Truncated.incl n m h).op U Y ≪≫
    Limits.HasLimit.isoOfEquivalence
      (SimplexCategory.Truncated.incl.structuredArrowEquiv n m h Y)
      (Iso.refl _) ≪≫
    (Functor.RightKanExtension.objIsoLimit
      (SimplexCategory.Truncated.inclusion n).op U
      ((SimplexCategory.Truncated.inclusion m).op.obj Y)).symm

namespace appIso

end appIso

namespace iso

end iso

end coskeleton.restriction

namespace skeleton.restriction

/-- The full skeleton unit, restricted to an intermediate truncation level. -/
@[stacks 018N "restricted objectwise skeleton unit"]
noncomputable def unit {n : ℕ} (U : SimplicialObject.Truncated C n)
    (m : ℕ) (h : n ≤ m) [U.HasSkeleton] :
    U ⟶ (SimplexCategory.Truncated.incl n m h).op ⋙
      (SimplicialObject.truncation m).obj U.skeleton :=
  (SimplexCategory.Truncated.inclusion n).op.leftKanExtensionUnit U

/-- The componentwise comparison between the intermediate skeleton and the restricted full
skeleton, expressed entirely in canonical colimit coordinates. -/
@[stacks 018N "componentwise intermediate skeleton comparison"]
noncomputable def appIso {n : ℕ} (U : SimplicialObject.Truncated C n)
    (m : ℕ) (h : n ≤ m) [U.HasPointwiseSkeleton]
    (Y : (SimplexCategory.Truncated m)ᵒᵖ) :
    (Between.skeleton U m h).obj Y ≅
      ((SimplicialObject.truncation m).obj U.skeleton).obj Y :=
  (SimplexCategory.Truncated.incl n m h).op.leftKanExtensionObjIsoColimit U Y ≪≫
    Limits.HasColimit.isoOfEquivalence
      (SimplexCategory.Truncated.incl.costructuredArrowEquiv n m h Y)
      (Iso.refl _) ≪≫
    ((SimplexCategory.Truncated.inclusion n).op.leftKanExtensionObjIsoColimit U
      ((SimplexCategory.Truncated.inclusion m).op.obj Y)).symm

namespace appIso

end appIso

namespace iso

end iso

end skeleton.restriction

end CategoryTheory.SimplicialObject.Truncated.Between
