/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback

/-! # Comparison of scheme and algebraic-space conormal sheaves

Restriction identifies the conormal sheaf of an immersion of schemes with the
scheme conormal sheaf and intertwines their canonical functorial maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (Scheme)
open CategoryTheory.Sheaf.InternalModule
open TopologicalSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace Hom.Conormal

/-- The coborder open of an immersion of schemes over `S`, as an object of `Over S`. -/
abbrev schemeCoborder {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] : Over S :=
  { left := i.left.coborderRange.toScheme
    right := ⟨⟨⟩⟩
    hom := i.left.coborderRange.ι ≫ X.hom }

/-- Compatibility of the coborder open immersion with the structure morphisms over `S`. -/
theorem schemeCoborderι_w {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    i.left.coborderRange.ι ≫ X.hom = (schemeCoborder i).hom :=
  rfl

/-- The coborder open immersion of an immersion of schemes over `S`, as a morphism
in `Over S`. -/
def schemeCoborderι {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    schemeCoborder i ⟶ X :=
  Over.homMk i.left.coborderRange.ι (schemeCoborderι_w i)

/-- The canonical structure-algebra map presenting the scheme coborder kernel ideal. -/
noncomputable abbrev schemeCoborderUnitToPushforward {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :=
  SheafOfModules.RingedSite.KernelIdeal.map
    (RingedSpace.Hom.commRingSheafPushforwardMap i.left.liftCoborder.toShHom)

/-- The categorical kernel and its chosen kernel-subobject representative agree canonically. -/
noncomputable def schemeCoborderKernelIso {Z X : Over S} (i : Z ⟶ X)
    [AlgebraicGeometry.IsImmersion i.left] :
    kernel (schemeCoborderUnitToPushforward i) ≅
      RingedSpace.Hom.kernelIdealSheaf i.left.liftCoborder.toShHom :=
  (kernelSubobjectIso (schemeCoborderUnitToPushforward i)).symm

end Hom.Conormal

end AlgebraicGeometry.AlgebraicSpace
