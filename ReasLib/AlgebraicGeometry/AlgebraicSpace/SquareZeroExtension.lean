/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Quotient
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.CommRingHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import Mathlib.CategoryTheory.Category.Cat

/-! # Square-zero algebra extensions of the structure sheaf -/

@[expose] public section

-- Transparent constructions refer to private section functions and their proof laws.
-- This export-elaboration option preserves those implementation details as private.
set_option backward.privateInPublic true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open SheafOfModules.RingedSite


noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

namespace SquareZeroAlgebraExtension

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} {f : X ⟶ B} 

namespace Hom

end Hom

end SquareZeroAlgebraExtension

namespace SquareZeroAlgebraExtension

end SquareZeroAlgebraExtension

end AlgebraicGeometry.AlgebraicSpace.Hom
