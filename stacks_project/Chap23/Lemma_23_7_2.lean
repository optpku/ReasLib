/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.SquareZeroLift.Presentation
import StacksCheckRecall

@[expose] public section

/-!
# Presentation classes detected by the square-zero obstruction

`SquareZeroLift.theta` is the actual map from `H₂(A / IA)` to `S / IS`: it composes the
homology map induced by the lifted differential obstruction with the canonical quotient
augmentation.  `LiftedRelation.obstruction` is the concrete presentation class detected by that
map.
-/

/- Lemma 23.7.2 (Tag 09PT): realization of the lifted-relation obstruction by a class in
`H₂(A / IA)`. -/
open RingHom.SquareZeroExtension

universe u v w x y

section

variable {R' R : Type u} [CommRing R'] [CommRing R]
variable {S : Type y} [CommRing S] [Algebra R S]
variable {f : R' →+* R} [f.IsSquareZeroExtension]
variable {generators : ℕ → Type v}

variable {g : RingHom.SquareZeroExtension.Generator f}

variable {ι : Type w} {σ : Type x} [Fintype σ]

variable (h_finite : ∀ n : ℕ, Finite (generators n))

variable {Q : Algebra.Presentation R S ι σ}
variable (relation : Algebra.Presentation.LiftedRelation g Q)

end

#check @Algebra.Presentation.LiftedRelation
#check @Algebra.Presentation.LiftedRelation.obstruction

