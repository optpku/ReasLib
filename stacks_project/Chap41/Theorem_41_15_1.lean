/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening

open AlgebraicGeometry CategoryTheory

universe u

/- Theorem 41.15.1: if `S₀ ⟶ S` is a thickening and `X` is étale over `S`, then
base change induces a bijection from `S`-morphisms `Y ⟶ X` to `S₀`-morphisms between
their pullbacks. -/

