/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Homotopy.CylinderShortComplex
import StacksCheckRecall

/-!
@stack 01A3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

namespace ChainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (A : ChainComplex C ℤ)

/- Lemma 14.29.2 (01A3), canonical data: the cylinder extension is represented by the bundled
short complex `A ⊞ A ⟶ A.cylinder ⟶ A⟦-1⟧`, together with its chosen degreewise splitting. -/

/- Lemma 14.29.2 (01A3): the canonical cylinder sequence is short exact. -/

/- Lemma 14.29.2 (01A3), boundary identification: the connecting map of the cylinder extension is
the shifted difference `(𝟙 A, -𝟙 A)⟦-1⟧'`. -/

end ChainComplex

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : ChainComplex C ℤ}
variable (ι : A ⊞ A ⟶ B) (ρ : B ⟶ D) (w : ι ≫ ρ = 0)
variable (hS : (ShortComplex.mk ι ρ w).ShortExact)
variable (s : ∀ n : ℤ, D.X n ⟶ B.X n)
variable (hs : ∀ n : ℤ, s n ≫ ρ.f n = 𝟙 (D.X n))

/- Lemma 14.29.2 (01A3), canonical data: the splitting formula gives the distinguished morphism
to the cylinder short complex, identity on `A ⊞ A` and equal to `f` on the right term. -/

/- Its middle component is the explicit canonical lift assembled degreewise from the chosen
splittings. -/

/- The canonical morphism respects the source and cylinder splittings in every degree. -/

/- Lemma 14.29.2 (01A3), library-facing classification: splitting-compatible morphisms are
equivalent to compatible maps on the two outer terms. -/

/- Lemma 14.29.2 (01A3), uniqueness: the generic universal property specializes directly to
the short exact sequence with its section-induced splitting. -/

/- The corresponding unbundled middle-map formulation is the same generic API specialized to the
chosen degreewise splitting. -/

end CategoryTheory.ShortComplex
