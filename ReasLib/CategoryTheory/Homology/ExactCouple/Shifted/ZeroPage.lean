/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.ExactCouple.Shifted
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zeroth Pages for Shifted Exact Couples

This module adjoins a specified zeroth page to the positive-page spectral sequence of a shifted
exact couple. It is a bridge for constructions where the first page is identified with the
homology of a shifted differential object; construction of the exact couple itself remains a
separate concern.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ShiftedExactCouple.ZeroPage

section ZeroPage

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S T : C ≌ C}

variable (K : Derived.Construction T)
variable (X : ShiftedExactCouple (S.trans T) T)
variable (Q : ShiftedDifferentialObject S.functor)

/-- The zero-based page family obtained by adjoining `Q.previousPage`, with shift `S`, to the
positive pages of an exact couple with initial shift `T ∘ S`. -/
@[stacks 0AMK]
def page (r : ℕ) : ShiftedDifferentialObject ((ShiftedSpectralSequence.zeroPageShift S T r).functor) :=
  match r with
  | 0 => Q.previousPage
  | r + 1 => (K.associatedSpectralSequence X).page ⟨r + 1, Nat.succ_pos _⟩

/-- The identification of the initial exact-couple page object with the inverse shift of
`Q.homology`.  The zero-based page family supplies the source-facing page-one bridge separately. -/
@[stacks 0AMK "(6)"]
abbrev homologyIso (e : X.E ≅ Q.previousPage.homology) :
    X.E ≅ S.functor.inv.obj Q.homology :=
  e ≪≫ ShiftedDifferentialObject.PreviousPage.homologyIso Q

end ZeroPage

end ShiftedExactCouple.ZeroPage
end CategoryTheory
