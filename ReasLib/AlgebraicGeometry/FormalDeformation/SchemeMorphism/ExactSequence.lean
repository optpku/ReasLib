/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.SchemeMorphism.Source
public import ReasLib.AlgebraicGeometry.FormalDeformation.SchemeMorphism.Target
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.KernelComparison
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.MapObstruction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
public import ReasLib.CategoryTheory.DerivedCategory.Ext

/-! # The infinitesimal exact sequence of a scheme morphism -/

@[expose] public section
open CategoryTheory AlgebraicGeometry Functor Limits
open Functor.Fiber ArtinianLocalAlgCat
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open scoped AlgebraicGeometry DerivedExt DualNumber RingedSpaceDerivedPullback
noncomputable section
universe u
variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatSchemeMorphismCat

variable {Λ k}

/-- Derivations `Der_k(O_Y, f_* O_X)`, realized as `Hom_{O_Y}(Ω_{Y/k}, f_* O_X)`. -/
abbrev derivations {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hY : Y ⟶ Spec (CommRingCat.of k)) : Type u :=
  Ω[hY.toShHom] ⟶ ((f.toShHom _*).obj (SheafOfModules.unit X.toRingedSpace.ringCatSheaf))

variable (Λ k)

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable (hX : X ⟶ Spec (CommRingCat.of k)) (hY : Y ⟶ Spec (CommRingCat.of k))
variable (hf : f ≫ hY = hX)

end FlatSchemeMorphismCat
