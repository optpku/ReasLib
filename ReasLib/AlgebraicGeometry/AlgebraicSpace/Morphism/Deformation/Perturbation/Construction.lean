/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.SquareZeroExtension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AdditiveComparison
public import ReasLib.LinearAlgebra.TensorProduct.Annihilated
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Point.Map
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleAtlasLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall

/-!
# Actual perturbations obtained on a common scheme atlas

The target atlas is pulled back along the supplied reference morphism and the supplied source
atlas. The given closed-immersion representations supply the reduced charts. The scheme-chart
perturbation is then glued in the actual target sheaf along this covering of the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

namespace AtlasPerturbation

variable {S : Scheme.{u}} {B X X' Y Y' : AlgebraicSpace S}
variable (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y) (a' : X' ⟶ Y')
 
variable (sqA : CommSq a iX iY a')

/-- The target chart is the scheme already supplied by the target's atlas. -/
abbrev targetAmbient : Over S := AtlasInput.scheme Y'

/-- Pull the supplied target atlas back along the actual reference map on the source atlas. -/
def sourceAmbient : Over S :=
  liftEtaleAtlas a' (AtlasInput.map X') (AtlasInput.map Y') (AtlasInput.representableEtale Y')

/-- The actual source-cover map retains the original source-atlas point. -/
def sourceAmbientMap : ofOver (sourceAmbient a') ⟶ X' :=
  liftEtaleAtlas_map a' (AtlasInput.map X') (AtlasInput.map Y')
    (AtlasInput.representableEtale Y')

/-- The reference map between the two actual ambient schemes. -/
def ambientReference : sourceAmbient a' ⟶ targetAmbient (Y' := Y') :=
  liftEtaleAtlas_fst a' (AtlasInput.map X') (AtlasInput.map Y')
    (AtlasInput.representableEtale Y')

variable (p : Y ⟶ B)

end AtlasPerturbation

end AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
