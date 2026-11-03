/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.EtaleCoordinates
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.17.1: a closed immersion between schemes smooth over `S` is, near every
point of its source, the pullback along an étale map of a standard coordinate inclusion
`𝔸ᵐ_S ⟶ 𝔸⁽ᵐ⁺ⁿ⁾_S`. -/

