/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Quotient

/-!
# Principal-open Čech imports for fraction classes

This module re-exports the principal-open Čech quotient interface. This
includes the diagonal action of a module morphism on a finite direct sum
and restriction of a module sheaf to the common zero locus of a finite
family of global sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace ModuleCech.LocalCohomology

variable {X : Scheme.{u}}

end ModuleCech.LocalCohomology

end
