/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ClassAction

/-!
# Differential graded imports for de Rham class actions

This module re-exports the de Rham class-action imports, including hypercohomology
and shifts of differential graded modules. The unit section and shifted morphisms
provide the setting for the action of a cohomology class on a complex.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
open RingedSite.Hom
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DeRham.ClassAction

variable {X S : Scheme.{u}} (p : X ⟶ S)

end AlgebraicGeometry.Scheme.DeRham.ClassAction
