/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Size

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry
open scoped Cardinal AlgebraicGeometry

#check (AlgebraicGeometry.Scheme.size : Scheme.{u} → Cardinal.{u})

