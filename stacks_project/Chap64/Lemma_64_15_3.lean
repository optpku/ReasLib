/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra
import StacksCheckRecall

@[expose] public section

open scoped MonoidAlgebra Ring

universe u v w

/- Lemma 64.15.3. The coefficient-ring trace of an endomorphism of a finite
projective `Λ[G]`-module is `Nat.card G` times its G-trace in `Λ♮`. -/

