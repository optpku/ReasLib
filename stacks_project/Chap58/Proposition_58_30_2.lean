/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Specialization.SmoothProper
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

universe u w

/- Proposition 58.30.2: if `f : X ⟶ S` is smooth and proper with geometrically
connected fibres, and `s' ↝ s` is a specialization with `ringChar κ(s) = 0`,
then the étale specialization map `π₁(X_{s̄'}) → π₁(X_{s̄})` is an isomorphism. -/

