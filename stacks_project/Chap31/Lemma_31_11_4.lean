/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion.Subobject

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped AlgebraicGeometry

universe u

/- Lemma 31.11.4: Let `X` be an integral scheme and let `ℱ` be a quasicoherent
`𝒪_X`-module. The torsion sections of `ℱ` form a quasicoherent `𝒪_X`-submodule, and the
quotient by this submodule is torsion free. -/

