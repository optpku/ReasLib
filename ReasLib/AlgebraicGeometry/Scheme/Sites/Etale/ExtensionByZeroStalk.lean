/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Geometric stalks of étale extension by zero

For an étale map `j : U ⟶ X` and a geometric point `x̄` of `X`, the stalk
formula for extension by zero involves the direct sum of the source stalks
over all lifts of `x̄` to `U`. The definition
`abelianExtensionByZero_stalkCoproduct` constructs this direct sum for
sheaves of abelian groups.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.GrothendieckTopology.Point

universe u

@[expose] public section

namespace AlgebraicGeometry.Scheme

private theorem abelianEtaleInverseImage_sheafFiber_comp_eq_id
    {X : Scheme.{u}} [HasColimitsOfSize.{u, u} AddCommGrpCat.{u}]
    {p q : X.smallEtaleTopology.Point} (f : p.fiber ⟶ q.fiber)
    (g : q.fiber ⟶ p.fiber) (h : f ≫ g = 𝟙 p.fiber)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Hom.sheafFiber ⟨f⟩).app G ≫ (Hom.sheafFiber ⟨g⟩).app G = 𝟙 _ := by
  have h' : (⟨g⟩ : p ⟶ q) ≫ (⟨f⟩ : q ⟶ p) = 𝟙 p := by
    apply hom_ext
    exact h
  simpa only [Hom.sheafFiber_comp, NatTrans.comp_app,
    Hom.sheafFiber_id, NatTrans.id_app] using
    congrArg (fun k : p ⟶ p ↦ (Hom.sheafFiber (A := AddCommGrpCat.{u}) k).app G) h'

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify U.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasCoproducts.{u} AddCommGrpCat.{u}]
variable [HasProducts.{u} AddCommGrpCat.{u}]
variable [HasColimitsOfSize.{u, u} AddCommGrpCat.{u}]
variable [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback j).op.HasLeftKanExtension P]
variable [((smallEtalePullback j).sheafPushforwardContinuous AddCommGrpCat.{u}
    X.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]

/-- The source coproduct of abelian stalks of `F` at geometric points of `U`
lifting a geometric point `xbar` of `X` along `j`. -/
noncomputable abbrev abelianExtensionByZero_stalkCoproduct
    (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (xbar : GeometricPoint X) :
    AddCommGrpCat.{u} :=
  ∐ fun u : GeometricPoint.Fiber j xbar ↦
    (GeometricPoint.toSmallEtalePoint u.point).sheafFiber.obj F

end AlgebraicGeometry.Scheme
