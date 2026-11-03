/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.NegativeCohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry ENat

universe u

/- Lemma 33.48.2 (Enriques-Severi-Zariski): on a proper scheme over a field, the first
cohomology of a coherent module whose closed-point stalks have depth at least two vanishes after
every sufficiently negative twist by an ample invertible module. -/

