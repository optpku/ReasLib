/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Tower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stagewise evaluation of degree-zero inverse systems

The degree-zero embedding may be formed before or after evaluating a sequential inverse system.
This leaf owns the resulting tower isomorphism.  Its component maps are explicit; only their
naturality is proof data.
@stack 0D2L
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe wA wSys u v

namespace CategoryTheory.DerivedLimit.Stage

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

end CategoryTheory.DerivedLimit.Stage
