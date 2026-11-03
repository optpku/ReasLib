/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Module
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Definition 37.59.2 (1): an object of `D(𝒪_X)` is relatively `m`-pseudo-coherent
exactly when it satisfies the compatible affine-open-cover criterion. -/

/- Definition 37.59.2 (2): an object of `D(𝒪_X)` is relatively pseudo-coherent
exactly when it is relatively `m`-pseudo-coherent for every `m : ℤ`. -/

/- Definition 37.59.2 (3): a module is relatively `m`-pseudo-coherent exactly when
its degree-zero derived realization is relatively `m`-pseudo-coherent. -/

/- Definition 37.59.2 (4): a module is relatively pseudo-coherent exactly when
its degree-zero derived realization is relatively pseudo-coherent. -/

/- Relative pseudo-coherence of a scheme module is equivalent to relative
`m`-pseudo-coherence in every degree. -/

