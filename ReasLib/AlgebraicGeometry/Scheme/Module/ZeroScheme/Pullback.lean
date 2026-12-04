/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme

/-!
# Imports for base change of zero schemes

This module gathers the zero scheme of a global section of an invertible module
and the pullback operations on invertible modules and their sections. It also
re-exports functoriality of ideal sheaves, which describes how the defining ideal
of a closed subscheme transforms under a scheme morphism.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X X' : Scheme.{u}} (f : X' ⟶ X)
variable (ℒ : X.Modules)  (s : ℒ.sections)

end AlgebraicGeometry.Scheme
