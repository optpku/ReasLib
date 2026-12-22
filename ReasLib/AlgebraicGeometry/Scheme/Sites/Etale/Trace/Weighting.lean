/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Trace.Integer
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PresheafPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Module
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Integer-weighted sums on étale stalks

For a locally quasi-finite morphism locally of finite type, `WeightingTrace.stalkDesc`
maps the direct sum of copies of an abelian sheaf's stalk at a geometric point of the
target back to that stalk. The summands are indexed by geometric lifts, and each
summand map is multiplication by the integer weight at the underlying source point.

The module also views abelian étale sheaves as sheaves of modules over the
universe-lifted integers and identifies the lift of the constant integer sheaf with
the constant sheaf of the corresponding coefficient module.
-/

-- Local declaration justification (metaprogramming implementation): Exposed constructors
-- require private proof laws to remain accessible under Lean module visibility checks.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Etale.FiniteSupport
open scoped BigOperators AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.WeightingTrace

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

/-- The image of the geometric point of a fibre lift is the base geometric point. -/
theorem fiberPoint_map_eq (ybar : GeometricPoint Y) (x : GeometricPoint.Fiber f ybar) :
    x.point.map f = ybar :=
  congrArg (fun h : Spec (.of ybar.K) ⟶ Y ↦
      ({ toFieldValuedPoint := FieldValuedPoint.of ybar.K h
         isAlgClosed := ybar.isAlgClosed } : GeometricPoint Y))
    x.fac

/-- Weighted sum of abelian stalks: the coproduct of copies of `F_ȳ` maps to
`F_ȳ` by `zsmul` with `w(x̄.image)` on the summand indexed by `x̄`. -/
def stalkDesc (w : X → ℤ) (ybar : GeometricPoint Y)
    (F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) :
    (∐ fun _ : GeometricPoint.Fiber f ybar ↦ (toSmallEtalePoint ybar).sheafFiber.obj F) ⟶
      (toSmallEtalePoint ybar).sheafFiber.obj F :=
  Sigma.desc fun x : GeometricPoint.Fiber f ybar ↦
    w x.point.image • 𝟙 ((toSmallEtalePoint ybar).sheafFiber.obj F)

/-- Coefficient functor sending an abelian group to the associated
`ULift ℤ`-module. -/
def addCommGrpToModule :
    AddCommGrpCat.{u} ⥤ ModuleCat.{u} (ULift.{u} ℤ) :=
  (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).inv ⋙
    ModuleCat.restrictScalars (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom

/-- Lift an abelian étale sheaf to a sheaf of `ULift ℤ`-modules. -/
def abelianToModule {S : Scheme.{u}}
    [S.smallEtaleTopology.HasSheafCompose addCommGrpToModule]
    (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)) :=
  (sheafCompose S.smallEtaleTopology addCommGrpToModule).obj F

/-- The constant integer sheaf, viewed as a sheaf of `ULift ℤ`-modules. -/
def constantIntegerModule (S : Scheme.{u})
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [S.smallEtaleTopology.HasSheafCompose addCommGrpToModule] :
    Sheaf S.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)) :=
  abelianToModule (constantIntegerSheaf S.smallEtaleTopology)

/-- Integer coefficient object as a `ULift ℤ`-module. -/
def integerModuleCoeff : ModuleCat.{u} (ULift.{u} ℤ) :=
  addCommGrpToModule.obj integerCoeff

/-- Comparison of the module lift of `underline ℤ` with the constant sheaf of
the coefficient module. -/
def constantIntegerModuleIso
    (S : Scheme.{u})
    [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
    [HasWeakSheafify S.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
    [S.smallEtaleTopology.HasSheafCompose addCommGrpToModule]
    [S.smallEtaleTopology.PreservesSheafification addCommGrpToModule] :
    constantIntegerModule S ≅
      (constantSheaf S.smallEtaleTopology
          (ModuleCat.{u} (ULift.{u} ℤ))).obj integerModuleCoeff :=
  (constantCommuteCompose S.smallEtaleTopology
      addCommGrpToModule).app integerCoeff

end AlgebraicGeometry.Scheme.Etale.WeightingTrace

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale

end
