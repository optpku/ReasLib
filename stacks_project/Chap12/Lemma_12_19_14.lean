/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict.Homology
import StacksCheckRecall

/-!
# Lemma 12.19.14

Source-facing check for the canonical identification of the associated graded of filtered
homology with the homology of the associated graded complex.  The concrete homology datum and
its fine-grained kernel/cokernel API are owned by ReasLib.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

noncomputable section

namespace CategoryTheory.FilteredObject.Hom

open FilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : FilteredObject C}

/- Lemma 12.19.14 [0128]: for a complex `A ⟶ B ⟶ D` of filtered objects with strict
differentials, `gr^p (ker β / im α)` is canonically the homology of the graded complex. -/

end CategoryTheory.FilteredObject.Hom
