/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Homology.SpectralSequence.PositivePage
public import ReasLib.CategoryTheory.Homology.PageTower
public import ReasLib.CategoryTheory.Homology.ShortComplex.Cycles

/-! # Cycles, boundaries and the transition on a positive page

The local cycles and boundaries live in the current page. The descending cycles and
ascending boundaries of `SpectralSequence.Tower` live in the first page.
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

end SpectralSequence
end CategoryTheory
