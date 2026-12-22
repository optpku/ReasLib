/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion
public import ReasLib.CategoryTheory.Monoidal.InvertibleQuotient.IsoClass
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.RingTheory.CompleteIntersection.Local.RingHom
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-!
# Excess conormal sheaf of a blowup

The exceptional square of a blowup, packaged as morphisms of `S`-schemes, and the
kernel of the canonical map `π^* C_{Z/X} ⟶ C_{E/X'}`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

/-- The closed center of an ideal sheaf, as a scheme over the same base. -/
abbrev centerOver {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) : Over S :=
  Over.mk (I.subschemeι ≫ X.hom)

/-- The base morphism of `centerOver` is the center immersion followed by the base morphism of
`X`. -/
theorem centerOver_hom {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    (centerOver I).hom = I.subschemeι ≫ X.hom := rfl

/-- The underlying scheme of `centerOver` is the closed subscheme of the center. -/
theorem centerOver_left {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    (centerOver I).left = I.subscheme := rfl

/-- The closed immersion of the center, as a morphism of `S`-schemes. -/
def centerι {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    centerOver I ⟶ X :=
  Over.homMk I.subschemeι

/-- The underlying scheme morphism of `centerι` is the closed-subscheme immersion of the
center. -/
theorem centerι_left {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    (centerι I).left = I.subschemeι := rfl

/-- `centerι` is the over-morphism associated to the center immersion. -/
theorem centerι_eq {S : Scheme.{u}} {X : Over S} (I : X.left.IdealSheafData) :
    centerι I = Over.homMk I.subschemeι := rfl

end AlgebraicGeometry.IsBlowup
