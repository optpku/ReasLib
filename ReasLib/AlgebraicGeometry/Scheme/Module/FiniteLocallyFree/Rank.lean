/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom

/-!
# Finite local rank for scheme modules

This leaf specializes the generic ringed-site finite-local-freeness predicates
to modules on the opens site of a scheme.  It is intentionally an abbreviation
layer: the defining mathematics remains owned by `SheafOfModules`.
-/

@[expose] public section

open AlgebraicGeometry
open TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module is finite locally free when it is finite locally free on
the opens ringed site of the scheme. -/
abbrev IsFiniteLocallyFree (F : X.Modules) : Prop :=
  SheafOfModules.IsFiniteLocallyFree F

/-- A scheme module is finite locally free of rank `r` when it has that rank
on the opens ringed site of the scheme. -/
abbrev IsFiniteLocallyFreeOfRank (r : ℕ) (F : X.Modules) : Prop :=
  SheafOfModules.IsFiniteLocallyFreeOfRank r F

end AlgebraicGeometry.Scheme.Modules
