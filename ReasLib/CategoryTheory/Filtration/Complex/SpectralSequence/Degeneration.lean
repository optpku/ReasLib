/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Realization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Single-row and single-column degeneration

A bounded convergent realization whose second page is concentrated in one row or one column has
only one graded piece in each relevant total degree.  The resulting comparison with the
cohomology of the underlying filtered complex is independent of any derived-functor
presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.SpectralSequence.Realization

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace PageTwo

end PageTwo

namespace Degeneration

end Degeneration

end CategoryTheory.FilteredComplex.SpectralSequence.Realization
