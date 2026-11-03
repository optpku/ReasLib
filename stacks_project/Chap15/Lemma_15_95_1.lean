/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Koszul.PowerTower.Quotient
import StacksCheckRecall

/-!
# Noetherian powered Koszul towers

@stack 0921
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

variable {A : Type u} [CommRing A] {r : ℕ}

/- Lemma 15.95.1: over a Noetherian ring, the canonical powered-Koszul-to-quotient comparison
is an isomorphism of sequential pro-objects in `D(A)`. -/
section

variable [IsNoetherianRing A]

end

/- The source comparison is represented by explicit stage maps, a natural transformation, and
a sequential pro-object morphism. -/

section

variable [IsNoetherianRing A] {C : Type v} [Category.{w} C]

end
