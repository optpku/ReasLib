/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.SplitEpi.Homotopy
import StacksCheckRecall

@[expose] public section

/-!
@stack 019P

# Source-facing bridge for Lemma 14.26.9

The contraction of the Čech nerve of a split epimorphism is owned by ReasLib and is constructed
from mathlib's canonical extra degeneracy.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} (f : Y ⟶ X)
variable [HasPullbacks C]
variable (s : X ⟶ Y) (hs : s ≫ f = 𝟙 X)

/- Lemma 14.26.9: factorwise, the section-induced Čech-nerve endomorphism composes each
wide-pullback projection with `f ≫ s`. -/

/- Lemma 14.26.9 (1): the Čech-nerve endomorphism induced by `f ≫ s` is simplicially homotopic
to the identity. -/

/- Lemma 14.26.9 (2): the Čech nerve is homotopy equivalent to the constant simplicial object on
the target of the split epimorphism. -/

end CategoryTheory
