/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.LocalAlgebra.Flattening.Corepresentability
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u w

namespace LocalAlgCat.Flattening

variable (A : Type u) (B : Type u) (M : Type w)
variable [CommRing A] [HenselianLocalRing A]
variable [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
variable [AddCommGroup M] [Module B M]

section Finite

variable [Algebra.EssFiniteType A B] [Module.Finite B M]

/- Theorem 38.24.1: the closed-point flattening functor of a finite module over an
essentially finite type local algebra over a henselian base is corepresented by a quotient
of the base. -/

/- The pointwise characterization identifies closed-point flatness with annihilation of the
corepresenting ideal. -/

end Finite

/- For a fixed ideal, the categorical corepresentation is equivalent to its pointwise
annihilation criterion. -/

section FinitePresentation

variable [Algebra.EssFinitePresentation A B] [Module.FinitePresentation B M]

/- Under finite-presentation hypotheses, the corepresenting ideal may be chosen finitely
generated. -/

end FinitePresentation

end LocalAlgCat.Flattening
