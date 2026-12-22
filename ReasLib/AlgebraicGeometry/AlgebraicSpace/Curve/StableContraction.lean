/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.OverMap
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import ReasLib.AlgebraicGeometry.Scheme.LocalRing.Completion
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.PowerSeries.Multicross
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Shift
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.TStructure
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Curve.StableCurves
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.OverField
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Semistable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricallyReducedFibres
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Grothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.Chart
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.LocalPresentation
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Homology

/-!
# Global contraction of a prestable family of curves to a stable family

A prestable family of curves of genus at least two over a scheme admits a
factorization through a stable family, unique up to unique isomorphism over
the base. The morphism of total spaces is a cohomological contraction after
every base change, and on residue-field fibres it is a stable contraction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace Spaces
namespace Curves

/-- The field-valued point of `S` given by `Spec κ(s) ⟶ S`. -/
def residueFieldPoint {S : Scheme.{u}} (s : S) :
    FieldValuedPoint (ofOver (Over.mk (𝟙 S))) :=
  FieldValuedPoint.of (S.residueField s) (S.fromSpecResidueField s) (residueFieldHom S s)

/-- The morphism of `residueFieldPoint s` into `S` is `residueFieldHom S s`. -/
theorem residueFieldPoint_hom {S : Scheme.{u}} (s : S) :
    (residueFieldPoint s).hom = residueFieldHom S s :=
  rfl

/-- The residue-field fibre of `f` at `s` is the field-valued fibre over
`residueFieldPoint s`. -/
theorem fiber_eq_fieldFiber {S : Scheme.{u}} {X : AlgebraicSpace S}
    (f : X ⟶ ofOver (Over.mk (𝟙 S))) (s : S) :
    fiber f s = fieldFiber f (residueFieldPoint s) :=
  rfl

/-- The residue-field fibre of `f` at `s`, viewed as a scheme over `κ(s)`
after a representing isomorphism. -/
def residueFibreScheme {S : Scheme.{u}} {X : AlgebraicSpace S}
    (f : X ⟶ ofOver (Over.mk (𝟙 S))) (s : S) (T : Over S)
    (e : fiber f s ≅ ofOver T) :
    SchemeOverField (S.residueField s) :=
  ofFibreScheme (residueFieldPoint s) T e

/-- The underlying scheme of `residueFibreScheme f s T e` is the representing
scheme `T`. -/
theorem residueFibreScheme_left {S : Scheme.{u}} {X : AlgebraicSpace S}
    (f : X ⟶ ofOver (Over.mk (𝟙 S))) (s : S) (T : Over S)
    (e : fiber f s ≅ ofOver T) :
    (residueFibreScheme f s T e).left = T.left :=
  rfl

/-- The structure morphism of `residueFibreScheme f s T e` is the scheme
morphism underlying the comparison of `T` with `Spec κ(s)` over `S`. -/
theorem residueFibreScheme_hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (f : X ⟶ ofOver (Over.mk (𝟙 S))) (s : S) (T : Over S)
    (e : fiber f s ≅ ofOver T) :
    (residueFibreScheme f s T e).hom =
      (yonedaEquiv
          (e.inv ≫ fieldFiberToSpec f (residueFieldPoint s) :
            yoneda.obj T ⟶ yoneda.obj (residueFieldPoint s).overObj)).left :=
  rfl

/-- The scheme morphism of residue-field fibres induced by `c` commutes with
the structure morphisms to `Spec κ(s)`. -/
theorem fiberSchemeHom_over {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ ofOver (Over.mk (𝟙 S))} {q : Y ⟶ ofOver (Over.mk (𝟙 S))}
    (c : X ⟶ Y) (hc : c ≫ q = f) (s : S) {TX TY : Over S}
    (eX : fiber f s ≅ ofOver TX) (eY : fiber q s ≅ ofOver TY) :
    (yonedaEquiv
          (eX.inv ≫ fiberMap c hc s ≫ eY.hom :
            yoneda.obj TX ⟶ yoneda.obj TY)).left ≫
        (residueFibreScheme q s TY eY).hom =
      (residueFibreScheme f s TX eX).hom := by
  have hcomp :
      (eX.inv ≫ fiberMap c hc s ≫ eY.hom) ≫
          (eY.inv ≫ fieldFiberToSpec q (residueFieldPoint s)) =
        eX.inv ≫ fieldFiberToSpec f (residueFieldPoint s) := by
    calc
      _ = eX.inv ≫ fiberMap c hc s ≫ fieldFiberToSpec q (residueFieldPoint s) := by
        convert (congrArg (fun k : fiber q s ⟶ fiber q s ↦
            eX.inv ≫ fiberMap c hc s ≫ k ≫ fieldFiberToSpec q (residueFieldPoint s))
            eY.hom_inv_id) using 1 <;> rfl
      _ = _ := congrArg (eX.inv ≫ ·) (overMap_snd c hc (residueFieldHom S s))
  change
    (Yoneda.fullyFaithful.preimage (eX.inv ≫ fiberMap c hc s ≫ eY.hom) ≫
      Yoneda.fullyFaithful.preimage
        (eY.inv ≫ fieldFiberToSpec q (residueFieldPoint s))).left =
      (Yoneda.fullyFaithful.preimage
        (eX.inv ≫ fieldFiberToSpec f (residueFieldPoint s))).left
  rw [← Yoneda.fullyFaithful.preimage_comp]
  exact congrArg (fun k : yoneda.obj TX ⟶ yoneda.obj (residueFieldPoint s).overObj ↦
    (Yoneda.fullyFaithful.preimage k).left) hcomp

/-- The morphism of residue-field fibres induced by `c`, as a morphism of
schemes over `κ(s)` after choosing representing isomorphisms. -/
def fiberSchemeHom {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ ofOver (Over.mk (𝟙 S))} {q : Y ⟶ ofOver (Over.mk (𝟙 S))}
    (c : X ⟶ Y) (hc : c ≫ q = f) (s : S) {TX TY : Over S}
    (eX : fiber f s ≅ ofOver TX) (eY : fiber q s ≅ ofOver TY) :
    residueFibreScheme f s TX eX ⟶ residueFibreScheme q s TY eY :=
  Over.homMk
    (yonedaEquiv
        (eX.inv ≫ fiberMap c hc s ≫ eY.hom :
          yoneda.obj TX ⟶ yoneda.obj TY)).left
    (fiberSchemeHom_over c hc s eX eY)

/-- The underlying scheme morphism of `fiberSchemeHom` is the Yoneda transpose
of the algebraic-space fibre map of `c`. -/
theorem fiberSchemeHom_left {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ ofOver (Over.mk (𝟙 S))} {q : Y ⟶ ofOver (Over.mk (𝟙 S))}
    (c : X ⟶ Y) (hc : c ≫ q = f) (s : S) {TX TY : Over S}
    (eX : fiber f s ≅ ofOver TX) (eY : fiber q s ≅ ofOver TY) :
    (fiberSchemeHom c hc s eX eY).left =
      (yonedaEquiv
          (eX.inv ≫ fiberMap c hc s ≫ eY.hom :
            yoneda.obj TX ⟶ yoneda.obj TY)).left :=
  rfl

namespace IsContractionToStable

end IsContractionToStable

end Curves
end Spaces
end AlgebraicGeometry.AlgebraicSpace
