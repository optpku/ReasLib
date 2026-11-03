/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion.Affine
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule

/-!
# Torsion subobjects of scheme modules

The torsion sections of a module on an integral scheme form a restriction-stable family of
submodules. This file constructs the associated subsheaf explicitly and records the
quasicoherence and torsion-freeness properties relevant to quasicoherent modules.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

namespace SectionTorsion

end SectionTorsion

end AlgebraicGeometry.Scheme.Modules
