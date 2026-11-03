/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.ExactSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

/- Lemma 44.4.2 (1): if the structure sheaf of every base scheme is isomorphic to
   the pushforward of the structure sheaf after base change, then pullback from `T` to
   `T ⊗ X` is injective on Picard groups. -/

/- Lemma 44.4.2 (2): under the same structure-sheaf hypothesis, a Picard class on
   `T ⊗ X` maps to the base point of `Pic_{X/S}(T)` exactly when it is pulled back
   from a Picard class on `T`. -/

end AlgebraicGeometry.RelativePicard
