/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion

open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry

universe u

/- Definition 31.11.2: Let `X` be an integral scheme and let `ℱ` be a quasicoherent
`𝒪_X`-module. A local section is torsion when its germ is torsion at every point, and `ℱ` is
torsion free exactly when every torsion local section is zero. -/

