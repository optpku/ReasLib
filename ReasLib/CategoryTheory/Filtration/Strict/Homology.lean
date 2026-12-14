/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import ReasLib.CategoryTheory.Filtration.Strict.Subquotient
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of Strict Complexes of Filtered Objects

For a two-step complex of filtered objects with strict differentials, this file presents the
graded piece of `ker β / im α` as a left homology datum for the associated graded complex.
The resulting comparison with `ShortComplex.homology` is therefore supplied by Mathlib's
canonical homology-data API rather than by an ad hoc isomorphism construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

open DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D : DecreasingFilteredObject C}

namespace Graded

namespace ShortComplex

/-- The short complex on the `p`-th graded pieces induced by a two-step filtered complex. -/
noncomputable abbrev of
    (f : A ⟶ B) (g : B ⟶ D) (hfg : f ≫ g = 0) (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (gradedPieceMap f p) (gradedPieceMap g p)
    (gradedPieceMap_comp_zero f g hfg p)

end ShortComplex

namespace Kernel

namespace Cycles

end Cycles

namespace Cycles

end Cycles

end Kernel

namespace ShortComplex

namespace Cycles

end Cycles

namespace Homology

end Homology

end ShortComplex

end Graded

end CategoryTheory.DecreasingFilteredObject.Hom
