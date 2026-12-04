/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Sections of ideal-power quotients

This module re-exports the interface for taking global sections of the successive
ideal-power quotients of a module sheaf. It also exports ideal subobjects of
schemes and the transition maps and shifts of sequential inverse systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentCompletion

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.CoherentCompletion
