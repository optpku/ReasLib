/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.Different
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing.TraceSection
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Imports for base change of the different

This module gathers the relative dualizing, different, and trace imports
for flat quasi-finite morphisms. It also re-exports invertible scheme
modules and the functoriality of ideal sheaves and closed immersions,
which provide the ideal-sheaf and closed-subscheme language for base
change.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {f' : Y' ⟶ X'}
variable [IsNoetherian X] [IsNoetherian Y] [IsNoetherian X'] [IsNoetherian Y']
variable [Flat f] [Scheme.Hom.QuasiFinite f]
variable [Flat f'] [Scheme.Hom.QuasiFinite f']

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf
