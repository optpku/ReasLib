/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Sheaf CategoryTheory.DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

/- Lemma 59.92.5: for a proper morphism, bounded-below étale complexes satisfy the
projection formula when the first complex has torsion cohomology. Abelian sheaves are
represented by modules over `ULift.{u} ℤ`, canonically identified with integer modules
by `ULift.ringEquiv`. Both tensor expressions are bounded below. -/

end

end
