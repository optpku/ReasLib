/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.TensorInternalHom

/-!
# Internal endomorphism comparison maps

This file provides tensoring and conjugation maps for internal endomorphism objects of scheme
modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
