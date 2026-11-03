/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyClosed.FinitePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 32.14.2 (1): for a quasi-compact morphism of schemes, universal closedness is
equivalent to closedness of every base change by a morphism locally of finite presentation. -/

/- Lemma 32.14.2 (2): for a quasi-compact morphism of schemes, universal closedness is
equivalent to closedness after base change along every relative affine-space projection
`AffineSpace (ULift.{u} (Fin n)) S ↘ S`. -/

