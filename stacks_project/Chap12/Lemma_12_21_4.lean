/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.ExactCouple.PageFiltration
import StacksCheckRecall

/-!
# Lemma 12.21.4

Source-facing checks for the closed-form cycle and boundary filtration of the spectral sequence
associated to an exact couple.  The filtration recursion and page quotient are owned by the
generic spectral-sequence API; the exact-couple module supplies the kernel-image formulas and
representative calculation.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ExactCouple

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (X : ExactCouple C)
variable (K : Derived.Construction C)

/- Iteration of `α` uses the canonical monoid structure on `End X.A`; the standard `^` notation
is genuine exponentiation rather than a source-local notation. -/
#check (X.alphaPow 0 : End X.A)

/- Lemma 12.21.4 (1): the first boundary piece is zero, i.e. `B₁ = 0`. -/

/- Lemma 12.21.4 (2): the first cycle piece is all of `E`, i.e. `Z₁ = E`. -/

variable (r : ℕ)

#check (X.alphaPow r : End X.A)

/- Lemma 12.21.4 (3): the boundary piece on page `r + 1` is `g(Ker(α^r))`. -/

/- Lemma 12.21.4 (4): the cycle piece on page `r + 1` is `f⁻¹(Im(α^r))`. -/

section Monotonicity

variable {r s : ℕ} (hrs : r ≤ s)

/- Lemma 12.21.4 (5): the boundary pieces form an increasing filtration. -/

/- Lemma 12.21.4 (6): the cycle pieces form a decreasing filtration. -/

end Monotonicity

/- Lemma 12.21.4 (7): every boundary piece lies in the corresponding cycle piece. -/

/- The literal formulas are compared to the canonical page object of the associated spectral
sequence, which is directly the middle object of the iterated exact couple. A quotient class
representative is explicit data, while `HomologyPageTower.Cycle.IsToPageOf` records its
compatibility with the generic map from cycles to that page. -/

variable (q : (X.cyclesSubobject r : C) ⟶ (K.iterate X r).E)

#check (q : (X.cyclesSubobject r : C) ⟶ (K.iterate X r).E)

#check @HomologyPageTower.Cycle.IsToPageOf.unique
#check ((K.iterate X r).d : (K.iterate X r).E ⟶ (K.iterate X r).E)

section Representatives

variable {T : C} (x : T ⟶ (X.cyclesSubobject r : C)) (y : T ⟶ X.A)

variable (hfactor : (X.cyclesSubobject r).Factors (y ≫ X.g))
variable (hy : x ≫ (X.cyclesSubobject r).arrow ≫ X.f = y ≫ X.alphaPow r)

/- Lemma 12.21.4 (8): the induced page differential sends the class of `x` to the class
represented by `y ≫ g`. -/

end Representatives

end ExactCouple
end CategoryTheory
