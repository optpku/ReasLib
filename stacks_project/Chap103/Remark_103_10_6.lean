/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Monoidal
import StacksCheckRecall

/-! # Symmetric monoidal inclusions and quasi-coherent coreflection -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver

universe u

variable {S : Scheme.{u}}

/- Remark 103.10.6: the constructed quasi-coherent coreflector is symmetric
strong monoidal, as are the inclusions of the tensor-closed module categories. -/

