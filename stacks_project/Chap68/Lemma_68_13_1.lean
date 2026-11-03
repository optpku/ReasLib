/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldCover
import StacksCheckRecall

/-!
# Field-spectrum morphisms into an algebraic space with a flat surjective field cover

If an algebraic space over a scheme admits one surjective flat morphism from the
spectrum of a field, then every morphism from the spectrum of a field is
surjective and flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.13.1: Let S be a scheme. Let Z be an algebraic space over S.
Let k be a field and let Spec(k) → Z be surjective and flat. Then any morphism
Spec(k') → Z where k' is a field is surjective and flat. -/

end AlgebraicGeometry.AlgebraicSpace
