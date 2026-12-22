/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.SpecStalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.RelationFiniteFibre
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Weak
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Stalk
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import ReasLib.CategoryTheory.Sites.Point.Construction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk

/-! # Pointed open scheme charts and their stalk spectra -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A pointed scheme over the base with an open immersion into an algebraic space. -/
structure OpenImmersionChart {S : Scheme.{u}} (X : AlgebraicSpace S) where
  /-- The source scheme over the base. -/
  U : Over S
  /-- The chart morphism. -/
  ι : ofOver U ⟶ X
  /-- The marked point of the chart. -/
  u : U.left
  /-- The chart morphism is an open immersion. -/
  isOpenImmersion : IsOpenImmersion ι

namespace OpenImmersionChart

/-- The spectrum of the local ring at the marked point, viewed over the base scheme. -/
def stalkOver {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) : Over S :=
  specStalkOver c.U c.u

/-- The stalk spectrum of a pointed chart is the spectrum of its marked scheme stalk. -/
theorem stalkOver_eq {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    c.stalkOver = specStalkOver c.U c.u :=
  rfl

/-- The canonical map from the spectrum of the marked local ring into the algebraic space. -/
def stalkMap {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    ofOver c.stalkOver ⟶ X :=
  fromSpecStalk c.ι c.u

/-- The canonical stalk map is the scheme stalk map followed by the chart morphism. -/
theorem stalkMap_eq {S : Scheme.{u}} {X : AlgebraicSpace S} (c : OpenImmersionChart X) :
    c.stalkMap = fromSpecStalk c.ι c.u :=
  rfl

end OpenImmersionChart

end AlgebraicGeometry.AlgebraicSpace
