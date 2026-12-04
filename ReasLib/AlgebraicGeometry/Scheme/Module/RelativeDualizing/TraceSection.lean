/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Imports for the trace section of the relative dualizing sheaf

This module re-exports the algebraic trace-element imports together
with the relative dualizing sheaf and flatness of scheme morphisms.
These imports provide the setting for interpreting algebra traces
on affine opens as sections of the relative dualizing sheaf for
flat, locally quasi-finite morphisms.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

variable {X Y : Scheme.{u}} {f : Y ⟶ X}
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [LocallyOfFiniteType f] [LocallyQuasiFinite f] [Flat f]

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
