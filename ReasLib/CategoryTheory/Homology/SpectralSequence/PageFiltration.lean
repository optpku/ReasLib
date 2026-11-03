/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage
public import ReasLib.CategoryTheory.Homology.PageTower
public import ReasLib.CategoryTheory.Homology.ShortComplex.Cycles

/-!
# Page Filtrations of Spectral Sequences

Each graded entry of a spectral sequence determines a `HomologyPageTower`.  The cycle and
boundary filtrations, page quotients, and infinity page in this module are the graded-entry
specializations of the neutral tower API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace SpectralSequence

variable {κ : Type*} {c : ℤ → ComplexShape κ}

open scoped SpectralSequence

namespace PositivePage

/-- The cycles subobject on positive page `r` at grading `pq`. -/
@[stacks 011O "positive-page cycle owner"]
abbrev cycles
    (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) : Subobject E⟦r, pq⟧ :=
  kernelSubobject ((E.positivePage r).dFrom pq)

/-- The boundaries subobject on positive page `r` at grading `pq`. -/
@[stacks 011O "positive-page boundary owner"]
abbrev boundaries
    (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) : Subobject E⟦r, pq⟧ :=
  imageSubobject ((E.positivePage r).dTo pq)

/-- The canonical map from cycles on page `r` to the entry on page `r + 1`. -/
@[stacks 011O "positive-page transition"]
noncomputable def cyclesToNext
    (E : SpectralSequence C c 1) (pq : κ) (r : ℕ+) :
    (cycles E pq r : C) ⟶ E⟦r + 1, pq⟧ :=
  ShortComplex.Cycles.toHomology ((E.positivePage r).sc pq) ≫
    (PositivePage.homologyIso E pq r).hom

end PositivePage

namespace HomologyTower

namespace Map

end Map

section Functor

namespace Functor

end Functor

end Functor

end HomologyTower

namespace Cycle

end Cycle

namespace Boundary

end Boundary

section Infinity

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

namespace InfinityPage

end InfinityPage

namespace InfinityPage

end InfinityPage

end Infinity

/-- A spectral sequence degenerates at `E_r` when every differential on page `r` and later
pages vanishes. -/
@[stacks 011O]
def degeneratesAt (E : SpectralSequence C c 1) (r : ℕ+) : Prop :=
  ∀ (pq : κ) (s : ℕ+), r ≤ s → (E.positivePage s).dFrom pq = 0

end SpectralSequence
end CategoryTheory
