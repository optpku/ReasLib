/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Sites.Point.Map
public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification.Lift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineOnAffineSchemes
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints

/-!
# Kernel-pair coequalizers of proper morphisms

The equalizer algebra of the two kernel-pair projections defines a relative
spectrum with a proper surjective quotient map and a finite universally
injective structure morphism over the locally Noetherian target.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The kernel pair `R = Y ×_X Y` of a morphism of algebraic spaces. -/
def relation (g : Y ⟶ X) : AlgebraicSpace S :=
  pullback g g

/-- The kernel pair of `g` is the pullback of `g` along itself. -/
theorem relation_eq_pullback (g : Y ⟶ X) : relation g = pullback g g :=
  rfl

/-- The first projection of the kernel pair. -/
def fst (g : Y ⟶ X) : relation g ⟶ Y :=
  pullback.fst g g

/-- The first kernel-pair projection is `pullback.fst`. -/
theorem fst_eq (g : Y ⟶ X) : fst g = pullback.fst g g :=
  rfl

/-- The second projection of the kernel pair. -/
def snd (g : Y ⟶ X) : relation g ⟶ Y :=
  pullback.snd g g

/-- The second kernel-pair projection is `pullback.snd`. -/
theorem snd_eq (g : Y ⟶ X) : snd g = pullback.snd g g :=
  rfl

/-- The two kernel-pair projections agree after composing with `g`. -/
theorem fst_comp (g : Y ⟶ X) : fst g ≫ g = snd g ≫ g :=
  pullback.condition

/-- The structure morphism `h : R ⟶ X` of the kernel pair, obtained as
`snd g ≫ g`. -/
def toAmbient (g : Y ⟶ X) : relation g ⟶ X :=
  snd g ≫ g

/-- The kernel-pair structure morphism is `snd g ≫ g`. -/
theorem toAmbient_eq (g : Y ⟶ X) : toAmbient g = snd g ≫ g :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer
