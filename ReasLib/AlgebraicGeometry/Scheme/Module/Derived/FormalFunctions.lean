/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionMap
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic

/-!
# Ingredients for derived formal functions

This module gathers the completion-map and derived pushforward interfaces for modules
on ringed sites and ringed spaces. On the scheme side it re-exports the basic derived
category of modules, pullback of ideal subobjects, and finite-type ideal sheaves,
whose ideals of sections on affine opens are finitely generated.
-/

@[expose] public section

open CategoryTheory SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.DerivedCompletion

open RingedSite.Hom.ModuleDerived

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived.DerivedCompletion
