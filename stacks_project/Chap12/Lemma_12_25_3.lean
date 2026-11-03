/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence.WeakSerre
import StacksCheckRecall

@[expose] public section

open CategoryTheory ComplexShape

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]
variable (hfin : HomologicalComplex₂.AntidiagonalSupport.Finite K)
variable (E₁ E₂ : CohomologicalSpectralSequence C 0)

/- Lemma 12.25.3 hypothesis [0132]: every antidiagonal contains only finitely many nonzero
bidegrees. -/
@[stacks 0132]
#check (HomologicalComplex₂.AntidiagonalSupport.Finite K : Prop)

/- Lemma 12.25.3 (1) [0132]: the first associated spectral sequence is bounded. -/

/- Lemma 12.25.3 (2) [0132]: the second associated spectral sequence is bounded. -/

/- Lemma 12.25.3 (3) [0132]: the first induced filtration on total cohomology is finite. -/

/- Lemma 12.25.3 (4) [0132]: the second induced filtration on total cohomology is finite. -/

/- Lemma 12.25.3 (5) [0132]: the first associated spectral sequence converges to total
cohomology. -/

/- Lemma 12.25.3 (6) [0132]: the second associated spectral sequence converges to total
cohomology. -/

section Membership

variable (P : ObjectProperty C) [ObjectProperty.IsWeakSerreClass P]
variable {r : ℤ} (hr : (0 : ℤ) ≤ r)
variable (hpageFirst : ∀ p q : ℤ, P ((E₁.page r hr).X (p, q)))
variable (hpageSecond : ∀ p q : ℤ, P ((E₂.page r hr).X (p, q)))

/- Lemma 12.25.3 (7) [0132]: pagewise membership in a weak Serre class for the first spectral
sequence propagates to total cohomology. -/

/- Lemma 12.25.3 (8) [0132]: pagewise membership in a weak Serre class for the second spectral
sequence propagates to total cohomology. -/

end Membership
