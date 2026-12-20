/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Image
public import ReasLib.Analysis.Convex.Process.Indicator

/-!
# Infimal images under set-valued maps

The infimal image of an extended-real function under a set-valued map takes
the infimum of its values on the inverse fiber at each output point. An empty
inverse fiber gives `⊤`.

If the function never takes the value `⊥`, its infimal image agrees with the
bifunction image formed using the indicator of the map's graph. The indicator
is zero on the graph and assigns `⊤` off the graph.
-/

@[expose] public section

namespace SetValuedOperator

/-- The infimal image of a function along a set-valued map takes the infimum over
the inverse fiber at each output point. -/
noncomputable def infimalImage {U X : Type*} (A : SetValuedOperator U X) (f : U → EReal) :
    X → EReal :=
  fun x => sInf (f '' A.inverse x)

/-- A weight that avoids negative infinity can be pushed forward by taking the
weighted image under the indicator of the graph. -/
theorem infimalImage_eq_indicatorImage {U X : Type*}
    (A : SetValuedOperator U X) (f : U → EReal) (hf : ∀ u, f u ≠ ⊥) :
    A.infimalImage f = Bifunction.image (indicatorBifunctionSetValued A) f := by
  funext x
  change sInf (f '' A.inverse x) = ⨅ u, f u + extendedIndicator (A u) x
  apply le_antisymm
  · refine le_iInf fun u => ?_
    by_cases h : x ∈ A u
    · rw [extendedIndicator_of_mem h, add_zero]
      exact sInf_le ⟨u, h, rfl⟩
    · rw [extendedIndicator_of_not_mem h, EReal.add_top_of_ne_bot (hf u)]
      exact le_top
  · refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    change x ∈ A u at hu
    exact (iInf_le _ u).trans (by rw [extendedIndicator_of_mem hu, add_zero])

end SetValuedOperator
