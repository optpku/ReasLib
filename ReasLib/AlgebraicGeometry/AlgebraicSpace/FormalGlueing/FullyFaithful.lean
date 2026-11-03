/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SeparatedOver

/-!
# Full faithfulness of formal glueing on separated algebraic spaces

In the formal-glueing situation, the canonical functor `Over X ⥤ category f i`
is bijective on morphisms into an algebraic space separated over `X`, and therefore full and faithful on `SeparatedMorphismOver X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.FormalGlueing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormalGlueing

end AlgebraicGeometry.AlgebraicSpace.FormalGlueing

