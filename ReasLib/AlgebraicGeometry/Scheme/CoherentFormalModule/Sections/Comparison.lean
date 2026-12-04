/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Sections
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.PullbackSections
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler

/-!
# Sections of coherent formal modules and ideal-power quotients

This module reexports sections of coherent formal modules, quotients of
modules by ideal powers, and pullback of sections for the sheaf associated to
a module on an affine scheme. It also makes available the Mittag-Leffler
condition for inverse systems.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.SequentialInverseSystem Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end AlgebraicGeometry.Scheme.CoherentFormalModules
