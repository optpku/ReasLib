/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.RingTheory.CotangentComplex.KoszulRegular
import StacksCheckRecall

/-!
# Cotangent complex of a Koszul-regular quotient

Lemma 92.14.3 identifies `L_{B/A}` in `D(B)` with the conormal module `I/I²`
placed in cohomological degree `-1`, whenever `A → B` is surjective with
Koszul-regular kernel.
-/

open CategoryTheory
open CategoryTheory.Limits
open Algebra

universe u

/- Lemma 92.14.3. Let `A → B` be a surjective ring map whose kernel `I` is Koszul.
Then `L_{B/A}` is quasi-isomorphic to `I/I²[1]`. -/

