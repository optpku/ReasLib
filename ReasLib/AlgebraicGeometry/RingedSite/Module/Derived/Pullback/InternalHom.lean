/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.CategoryTheory.Monoidal.Closed.Source
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact

/-! # Exact pullback and derived sheaf internal Hom -/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.Pullback.DerivedInternalHom

open RingedSite.Hom.ModuleDerived.InternalHom

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [K.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (G : C ⥤ D) [G.IsContinuous J K] [RepresentablyFlat G]
variable {O : Sheaf J CommRingCat.{max u v}} {O' : Sheaf K CommRingCat.{max u v}}
variable (b : O ⟶ (G.sheafPushforwardContinuous CommRingCat.{max u v} J K).obj O')
variable [(PresheafOfModules.pushforward.{max u v} (ringMap G b).hom).IsRightAdjoint]

variable (h : exactFunctor (ringedSiteModuleCategory J O)
  (ringedSiteModuleCategory K O') (SheafOfModules.pullback.{max u v} (ringMap G b)))

private def exactPullback :
    ringedSiteModuleCategory J O ⥤ₑ ringedSiteModuleCategory K O' := ⟨SheafOfModules.pullback.{max u v} (ringMap G b), h⟩

end SheafOfModules.Pullback.DerivedInternalHom
