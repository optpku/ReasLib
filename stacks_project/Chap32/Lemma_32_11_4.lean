/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ClosedImmersion
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 32.11.4

Let `i : Z ⟶ X` be a closed immersion inducing a homeomorphism of underlying
topological spaces. For an invertible module `L` on `X`, its pullback to `Z` is
ample if and only if `L` is ample.
-/

