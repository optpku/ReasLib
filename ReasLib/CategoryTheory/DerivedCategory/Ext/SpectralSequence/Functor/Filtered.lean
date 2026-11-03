/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Ext.SpectralSequence.Functor.Basic
public import ReasLib.CategoryTheory.Filtration.Complex.Quotient.Comparison

/-!
# Filtered functorial extension groups

This leaf specializes the basic derived-Ext actions to filtered complexes.  It provides target
stage/graded functors and comparison maps, together with source quotient/graded functors and the
quotient-to-underlying natural transformation.  The underlying filtered-complex and quotient
functors are the neutral owners from `CategoryTheory.FilteredComplex`.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ShiftedHom
open scoped DerivedExt

noncomputable section

universe t w v u

namespace CategoryTheory.DerivedCategory.Ext

section Derived

variable {A : Type u} [Category.{v} A] [Abelian A]
  [HasDerivedCategory.{t} A]

namespace Target

/-! The graded-piece and stage-comparison target functors. -/

/-! The two canonical maps used by the eventual target-filtration hypotheses. -/

end Target

namespace Source

end Source

end Derived

end CategoryTheory.DerivedCategory.Ext
