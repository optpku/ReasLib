/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Completion
public import ReasLib.AlgebraicGeometry.BivariantClass.Vanishing
import Lean.Elab.Tactic.Omega

/-!
# Products with addition of cutoff parameters

Low output degrees multiply ambient images, using proper pushforward of each
relative input. High output degrees use the three mixed bivariant pairings;
both inputs cannot be ambient there. The output cutoff is `p + q`.
The integer-indexed completed carrier retains all cutoff degrees and its product
is given by finite nonnegative convolution and zero-extension. The fixed-cutoff-one
convolution remains a separate construction in `Cutoff.Completion`.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cutoff

variable {S : Scheme.{u}} [UniversallyCatenary S]
  (δ : S → ℤ) [IsDimensionFunction δ]
  {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
  (f : Z ⟶ X) [IsClosedImmersion f.left]

end AlgebraicGeometry.BivariantClass.Cutoff
