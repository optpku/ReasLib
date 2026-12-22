/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafificationCoefficients
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.Ring.Sheaf.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection

/-! # Bind proved sheafification certificates to the actual meromorphic owner

All certificates here live in the original coefficient universe. Proof
irrelevance identifies the existing owner types; no comparison is selected
from an admitted isomorphism existence statement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PullbackFactory
open PresheafOfModules SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.Sheafification

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

theorem additiveCertificate : HasWeakSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1} :=
  (CoefficientSheafification.additive (smallEtaleTopology X)).isRightAdjoint

theorem ringCertificate : HasWeakSheafify (smallEtaleTopology X) CommRingCat.{u + 1} :=
  (CoefficientSheafification.commRing (smallEtaleTopology X)).isRightAdjoint

theorem additiveW : (smallEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  CoefficientSheafification.additiveW (smallEtaleTopology X)

theorem ringW : (smallEtaleTopology X).WEqualsLocallyBijective CommRingCat.{u + 1} :=
  CoefficientSheafification.commRingW (smallEtaleTopology X)

end AlgebraicGeometry.AlgebraicSpace.MeromorphicConstruction.Sheafification
