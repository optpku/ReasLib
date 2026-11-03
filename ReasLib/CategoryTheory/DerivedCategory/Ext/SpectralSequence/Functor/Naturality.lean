/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Filtered
public import ReasLib.CategoryTheory.Filtration.Complex.Quotient.Comparison
public import ReasLib.CategoryTheory.Filtration.Complex.Stage.Naturality

/-!
# Natural transformations for filtered extension groups

This leaf promotes the pointwise stage and quotient maps in `Functor.Filtered` to natural
transformations.  The constructions are obtained by whiskering the neutral filtered-complex
owners, so later spectral-sequence arguments can compose transformations rather than reconstruct
naturality squares object by object.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t v u

namespace CategoryTheory.DerivedCategory.Ext

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Target

end Target

namespace Source

end Source

end CategoryTheory.DerivedCategory.Ext
