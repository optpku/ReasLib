/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample

/-!
# Ample families of invertible scheme modules

This leaf extends the single-module ampleness owner with the indexed-family
condition used for schemes that need several affine charts. The family owner
lives next to `Scheme.Modules.IsAmple`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {ι : Type v}

end AlgebraicGeometry.Scheme.Modules
