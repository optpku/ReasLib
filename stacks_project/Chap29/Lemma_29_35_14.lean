/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.LocalCriterion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

/- Lemma 29.35.14: For a scheme morphism locally of finite type, unramifiedness at a point is
equivalent to unramifiedness of its residue-field fibre there, vanishing of the two relevant
differential stalks and cotangent space, and the maximal-ideal equality with finite separable
residue-field extension. -/

/- The locally finite presentation variant replaces pointwise unramifiedness by pointwise
G-unramifiedness while retaining ordinary unramifiedness of the residue-field fibre. -/

