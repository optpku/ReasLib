/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AcyclicAugmentedComparison
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompletedTensorDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResidualHomology
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Roots-of-unity values for finite coefficient characters

For a finite coefficient ring `Λ` and a field `k`, `ActualCharacterRoots.RootValues`
is the additive form of the group of roots of unity of order dividing the
cardinality of `Λ` in an algebraic closure of `k`. The additive convention
allows these roots to serve as the target of additive characters.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Etale
noncomputable section
universe u

namespace ActualCharacterRoots
variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable (hΛ : IsUnit (Nat.card Λ : k))

abbrev RootValues := Additive (rootsOfUnity (Nat.card Λ) (AlgebraicClosure k))

variable (M : ModuleCat.{u + 1} Λ)

variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (ηbar : GeometricPoint (geometricBaseChange X))

end ActualCharacterRoots
