/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.SiteModels

/-!
# Derived module interfaces for comparing sites of a scheme

This module collects the derived module models for the Zariski and affine
sites of a scheme together with derived adjunction and K-flat pullback on
ringed sites. It also re-exports categorical tools for preadditive induced
functors, triangulated total derived functors, and linear equivalences.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

section SmallZariskiPullbackWitnesses

variable (X : Scheme.{u})

end SmallZariskiPullbackWitnesses

section AffineZariskiPullbackWitnesses

variable (X : Scheme.{u})

end AffineZariskiPullbackWitnesses

section AffineTopologyPullbackWitnesses

variable (X : Scheme.{u})

end AffineTopologyPullbackWitnesses

end AlgebraicGeometry.Scheme.DerivedQCoh
