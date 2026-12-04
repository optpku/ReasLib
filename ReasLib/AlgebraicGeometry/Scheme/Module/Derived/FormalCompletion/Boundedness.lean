/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator.HomotopyLimit
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology

/-!
# Boundedness imports for formal completion

This module re-exports the framework for compatible pseudo-coherent complexes
on the stages of a formal completion. It also exposes composition of derived
pushforwards, the homotopy limit imports for the quasicoherent coherator, and
the inheritance of quasi-compactness and quasi-separatedness along morphisms
of finite presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.moduleDerivedPushforward.Composition
open Scheme.ModuleDerived.Quasicoherent

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System

end AlgebraicGeometry.Scheme.ModuleDerived.FormalCompletion.System
