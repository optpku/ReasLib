/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.Map
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.Topology.Sheaves.Algebraic.DeRham.DirectImage
public import Mathlib.CategoryTheory.CommSq
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of relative de Rham complexes on ringed spaces

A commutative square of ringed spaces first induces a map between the inverse-image coefficient
sheaves.  This file makes that map, its associated morphism of coefficient ringed sites, and the
fixed-space de Rham map explicit.  These are the reusable data entering the canonical map into a
direct image complex.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham

variable {X' X S' S : RingedSpace.{u}}
variable {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}

/-- Pulling the base structure map around a commutative square gives a morphism
`f⁻¹h⁻¹𝒪_S ⟶ h'⁻¹𝒪_{S'}` on `X'`. -/
@[stacks 0FKQ "(2), inverse-image coefficient map"]
noncomputable def baseChangePullbackMap (sq : CommSq f h' h g) :
    (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj (RingedSpace.pullbackCoefficients h) ⟶
      RingedSpace.pullbackCoefficients h' :=
  (RingedSpace.Hom.StructureSheaf.compIso f h).hom ≫
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : X' ⟶ S ↦ k.hom.base) sq.w)).hom.app S.sheaf ≫
    (RingedSpace.Hom.StructureSheaf.compIso h' g).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} h'.hom.base).map (RingedSpace.Hom.inverseImageStructureSheafHomComm g)

/-- The coefficient morphism
`h⁻¹𝒪_S ⟶ f_*h'⁻¹𝒪_{S'}` adjoint to `baseChangePullbackMap`. -/
@[stacks 0FKQ "(2), coefficient map"]
noncomputable def baseChangeMap (sq : CommSq f h' h g) :
    RingedSpace.pullbackCoefficients h ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base).obj (RingedSpace.pullbackCoefficients h') :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.hom.base).homEquiv _ _)
    (baseChangePullbackMap sq)

/-- Restriction of module sheaves along the coefficient map of a commutative square. -/
abbrev coefficientRestriction (sq : CommSq f h' h g) :
    SheafOfModules
        (TopCat.Sheaf.ringSheafOfComm
          ((TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base).obj
            (RingedSpace.pullbackCoefficients h'))) ⥤
      Modules h :=
  restrictionAlong (J := Opens.grothendieckTopology X)
    (baseChangeMap (f := f) (h' := h') (h := h) (g := g) sq)

/-- The two-stage module direct image: first along the underlying continuous map, then by
restriction along the coefficient map of the commutative square. -/
abbrev stagedPushforward (sq : CommSq f h' h g) : Modules h' ⥤ Modules h :=
  TopCat.Sheaf.DeRham.DirectImage.modules f.hom.base (RingedSpace.pullbackCoefficients h') ⋙
    coefficientRestriction sq

variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

variable [HasWeakSheafify (Opens.grothendieckTopology X') AddCommGrpCat]
variable [(Opens.grothendieckTopology X').WEqualsLocallyBijective AddCommGrpCat]

end AlgebraicGeometry.RingedSpace.DeRham
