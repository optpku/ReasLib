/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Local charts for twist presentations of relative Proj

For an algebraic space `X` over a scheme `S`, a Zariski open of an object of the small
étale site of `X` gives an open immersion over `S`. Given an affine open of an étale atlas,
`chartFibreOver` pulls back the local relative Proj to that open. The fibre maps into the
twist space through the local cover, and its inclusion and projection to the base open
form a commutative square over `S`.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The scheme over `S` obtained by viewing a Zariski open of an object of `X_étale` as an
open subscheme. -/
def openImmersionOver (U : smallEtaleSite X) (W : U.left.left.Opens) : Over S :=
  Over.mk (W.ι ≫ U.left.hom)

/-- The open immersion of a Zariski open of `U`, as a morphism of schemes over `S`. -/
def openImmersionMap (U : smallEtaleSite X) (W : U.left.left.Opens) :
    openImmersionOver U W ⟶ U.left :=
  Over.homMk W.ι

/-- The open immersion of a Zariski open of `U`, as a morphism of algebraic spaces over `S`. -/
def openImmersionι (U : smallEtaleSite X) (W : U.left.left.Opens) :
    ofOver (openImmersionOver U W) ⟶ ofOver U.left :=
  ofOverMap (openImmersionMap U W)

/-! The section ring is formed before choosing any small graded-ring model. -/
namespace EtaleSectionRing

variable 
    (U : smallEtaleSite X)

end EtaleSectionRing

namespace AtlasAffineProjWitness

variable 
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V : atlas.left.left.affineOpens}

end AtlasAffineProjWitness

namespace AtlasAffineProjData

variable 
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V : atlas.left.left.affineOpens}

end AtlasAffineProjData

namespace AtlasAffineProjWitness

variable 
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V V' : atlas.left.left.affineOpens}

end AtlasAffineProjWitness

namespace AtlasAffineProjAtlasWitness

variable 
     {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}

end AtlasAffineProjAtlasWitness

/-- The scheme underlying the étale cover of a twist presentation. -/
abbrev localCoverOver {S : Scheme.{u}} {X : AlgebraicSpace S}
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left) : Over S :=
  Over.mk (localπ ≫ atlas.left.hom)

/-- The fibre of the local relative Proj over an affine open of the atlas, as a scheme over
`S`. -/
def chartFibreOver {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) : Over S :=
  Over.mk
    (CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι ≫
      localπ ≫ atlas.left.hom)

/-- `chartFibreOver` is the pullback of `localπ` along the affine open, viewed over `S`. -/
theorem chartFibreOver_hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    (chartFibreOver localπ V).hom =
      CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι ≫
        localπ ≫ atlas.left.hom :=
  rfl

/-- The open immersion of the affine-chart fibre into the local relative Proj, as a morphism
of schemes over `S`. -/
def chartFibreOverHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    chartFibreOver localπ V ⟶ localCoverOver atlas localScheme localπ :=
  Over.homMk
    (CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι)

/-- The underlying scheme morphism of `chartFibreOverHom` is the pullback projection. -/
theorem chartFibreOverHom_left {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    (chartFibreOverHom localπ V).left =
      CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι :=
  rfl

/-- The covering morphism of an affine-chart fibre into the twist space. -/
def chartFibreCoverHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens) :
    ofOver (chartFibreOver localπ V) ⟶ space :=
  ofOverMap (chartFibreOverHom localπ V) ≫ localCoverHom

/-- `chartFibreCoverHom` is `ofOverMap` of the fibre inclusion followed by the local covering
morphism. -/
theorem chartFibreCoverHom_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens) :
    chartFibreCoverHom localπ localCoverHom V =
      ofOverMap (chartFibreOverHom localπ V) ≫ localCoverHom :=
  rfl

set_option backward.privateInPublic true in
/-- The projection of an affine-chart fibre to its affine base open, over the ground scheme. -/
@[expose] private def fibreBaseHom {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) (V : atlas.left.left.affineOpens) :
    chartFibreOver localπ V ⟶ openImmersionOver atlas (V : atlas.left.left.Opens) :=
  Over.homMk (pullback.snd localπ (V : atlas.left.left.Opens).ι) (by
    change pullback.snd localπ (V : atlas.left.left.Opens).ι ≫
        ((V : atlas.left.left.Opens).ι ≫ atlas.left.hom) =
      pullback.fst localπ (V : atlas.left.left.Opens).ι ≫ localπ ≫ atlas.left.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ atlas.left.hom)
        (pullback.condition (f := localπ) (g := (V : atlas.left.left.Opens).ι)).symm).trans
          (Category.assoc _ _ _)))

/-- The fibre inclusion and base projection commute with the local structure morphism. -/
private theorem fibreBaseHom_comm {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) (V : atlas.left.left.affineOpens) :
    chartFibreOverHom localπ V ≫ (Over.homMk localπ rfl :
      localCoverOver atlas localScheme localπ ⟶ atlas.left) =
      fibreBaseHom localπ V ≫ openImmersionMap atlas (V : atlas.left.left.Opens) := by
  apply Over.OverMorphism.ext
  exact pullback.condition

namespace Twist

end Twist

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
