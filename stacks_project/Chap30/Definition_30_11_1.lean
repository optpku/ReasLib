/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Depth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped ENat

universe u

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]
variable (x : X) (k : ℕ)

/- Definition 30.11.1: A coherent module on a locally Noetherian scheme satisfies
Serre's condition `(S_k)` exactly when every stalk has depth at least the minimum of `k`
and the dimension of its support.
-/

