/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernCharacter

open AlgebraicGeometry CategoryTheory

universe u

/- Remark 42.56.5: The Chern character is a canonical ring homomorphism from
vector-bundle `K₀` to the completed rational nonnegative Chow-cohomology ring. -/

/- On a vector-bundle generator, the ring homomorphism is the componentwise
Chern character. -/

