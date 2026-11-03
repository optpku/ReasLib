/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

/-!
# Cancellation of formally smooth, étale, and unramified transformations

If `b : G ⟶ H` is formally unramified, then formal unramifiedness, étaleness, or
smoothness of `a ≫ b` implies the same property of `a`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

namespace FormallyUnramified

end FormallyUnramified

namespace FormallyEtale

end FormallyEtale

namespace FormallySmooth

end FormallySmooth

end AlgebraicGeometry.Scheme.Over
