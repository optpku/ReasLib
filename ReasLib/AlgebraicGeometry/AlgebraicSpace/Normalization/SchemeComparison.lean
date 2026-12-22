/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Descent.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineOnAffineSchemes
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization

/-!
# Scheme comparison for relative normalization of algebraic spaces

If `X` and `Y` are schemes over `S`, the algebraic-space relative
normalization of `ofOverMap f` is represented by the scheme-level relative
normalization `Scheme.Hom.normalization f.left`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme-level relative normalization of `f.left`, viewed as a scheme over
`S` via `Scheme.Hom.fromNormalization f.left ≫ Y.hom`. -/
def ofOverNormalization {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.QuasiCompact f.left]
    [AlgebraicGeometry.QuasiSeparated f.left] : Over S :=
  Over.mk (Scheme.Hom.fromNormalization f.left ≫ Y.hom)

/-- The underlying scheme of `ofOverNormalization f` is the scheme-level
relative normalization of `f.left`. -/
theorem ofOverNormalization_left {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.QuasiCompact f.left]
    [AlgebraicGeometry.QuasiSeparated f.left] :
    (ofOverNormalization f).left = Scheme.Hom.normalization f.left :=
  rfl

/-- The structure morphism of `ofOverNormalization f` is
`Scheme.Hom.fromNormalization f.left` over `S`. -/
theorem ofOverNormalization_hom {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.QuasiCompact f.left]
    [AlgebraicGeometry.QuasiSeparated f.left] :
    (ofOverNormalization f).hom = Scheme.Hom.fromNormalization f.left ≫ Y.hom :=
  rfl

/-- `Scheme.Hom.fromNormalization f.left` is a morphism over `S` from
`ofOverNormalization f` to `Y`. -/
theorem ofOverFromNormalization_w {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.QuasiCompact f.left]
    [AlgebraicGeometry.QuasiSeparated f.left] :
    Scheme.Hom.fromNormalization f.left ≫ Y.hom = (ofOverNormalization f).hom :=
  rfl

/-- The algebraic-space morphism `ofOver (ofOverNormalization f) ⟶ ofOver Y`
induced by the scheme-level `fromNormalization`. -/
def ofOverFromNormalization {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y)
    [AlgebraicGeometry.QuasiCompact f.left]
    [AlgebraicGeometry.QuasiSeparated f.left] :
    ofOver (ofOverNormalization f) ⟶ ofOver Y :=
  ofOverMap (Over.homMk (Scheme.Hom.fromNormalization f.left)
    (ofOverFromNormalization_w f))

end AlgebraicGeometry.AlgebraicSpace
