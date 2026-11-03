/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.KInjective

/-!
# Functoriality of filtered K-injective resolutions

A map of resolutions remembers the comparison with the original filtered-complex map.  This is
the reusable input needed by any functorial construction on filtered K-injective models.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.FilteredComplex.KInjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Map

end Map

end CategoryTheory.FilteredComplex.KInjectiveResolution
