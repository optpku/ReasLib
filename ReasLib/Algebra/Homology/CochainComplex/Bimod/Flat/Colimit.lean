/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bimod.Flat
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of flat modules over cochain monoids

This file owns the shape-polymorphic colimit API for relative graded flatness, relative
K-flatness, and their fixed-base conjunction.  The hypotheses separate the three mechanisms used
by the statements: existence of module colimits, exactness in the ambient category, and
cocontinuity of the relevant forgetful and balanced tensor functors.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v uI vI

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory (CochainComplex C ℤ)]
variable [HasCoequalizers (CochainComplex C ℤ)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : CochainComplex C ℤ,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable [MonoidalCategory (GradedObject ℤ C)]
variable [(CochainComplex.forgetToGraded C).LaxMonoidal]
variable [HasCoequalizers (GradedObject ℤ C)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
variable [∀ X : GradedObject ℤ C,
  PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
variable {A : Mon (CochainComplex C ℤ)}

namespace IsGradedFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

end Coproduct

end IsGradedFlat

namespace IsKFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

end Coproduct

end IsKFlat

namespace IsGoodAtBase

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (RightModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape I (LeftModule.tensorFunctor N)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (RightModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [∀ N : LeftModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]
variable [∀ N : LeftModule A,
  PreservesColimitsOfShape (Discrete I) (LeftModule.tensorFunctor N)]

end Coproduct

end IsGoodAtBase

namespace LeftModule

namespace IsGradedFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

end Coproduct

end IsGradedFlat

namespace IsKFlat

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

end Coproduct

end IsKFlat

namespace IsGoodAtBase

section Colimit

variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I (LeftModule A)]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [HasColimitsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape I (GradedObject ℤ C)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape I (CategoryTheory.Bimod.tensorFunctor M)]

end Colimit

section Coproduct

variable {I : Type uI}
variable [HasCoproductsOfShape I (LeftModule A)]
variable [HasCoproductsOfShape I C]
variable [HasExactColimitsOfShape (Discrete I) C]
variable [HasCoproductsOfShape I (GradedObject ℤ C)]
variable [HasExactColimitsOfShape (Discrete I) (GradedObject ℤ C)]
variable [∀ M : RightModule ((CochainComplex.forgetToGraded C).mapMon.obj A),
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]
variable [∀ M : RightModule A,
  PreservesColimitsOfShape (Discrete I) (CategoryTheory.Bimod.tensorFunctor M)]

end Coproduct

end IsGoodAtBase

end LeftModule

end CategoryTheory.Bimod

end
