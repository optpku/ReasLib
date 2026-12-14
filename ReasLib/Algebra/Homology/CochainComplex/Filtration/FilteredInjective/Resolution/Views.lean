/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective.Resolution.Target
public import ReasLib.CategoryTheory.Filtration.Complex.Finite.Bounded

/-!
# Functorial Views of Strict Filtered-Injective Resolution Targets

This leaf applies the canonical bounded homotopy quotient, graded-piece, and forgetful functors
to the explicit bounded target of a strict filtered-injective resolution.  Objects and morphisms
are defined only by applying existing functors to `Resolution.target`, `Resolution.comparison`,
and `Resolution.Map.targetMap`; no resolutions, lifts, or representatives are chosen here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DecreasingFilteredObject.Finite.Plus

noncomputable section

universe v u

namespace CochainComplex.FilteredInjectivePlus.Resolution

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ## Bounded homotopy view -/

namespace Map

end Map

/-! ## Graded-piece views -/

namespace Map

end Map

/-! ## Graded-piece homotopy views -/

namespace Map

end Map

/-! ## Underlying-complex views -/

namespace Map

end Map

/-! ## Underlying homotopy views -/

namespace Map

end Map

end CochainComplex.FilteredInjectivePlus.Resolution
