/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Support

/-!
# Canonical Bounded Replacement Square

This file packages the deterministic diagram obtained by first taking good upper and lower
filtered truncations and then lower-truncating the upper representative.  Objects and arrows are
explicit; finiteness, support, commutativity, and quasi-isomorphism remain separate propositions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Replace.Square

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Bounded

end Bounded

end CategoryTheory.FilteredComplex.Replace.Square
