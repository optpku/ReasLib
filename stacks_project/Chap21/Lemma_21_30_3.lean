/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import StacksCheckRecall
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.HigherDirectImage

@[expose] public section

/-!
# Lemma 21.30.3

Recall facade for the reusable topology-comparison higher-direct-image API.  The source-facing
comparison uses the continuous slice presentation, while
`Derived.Over.pushforwardDegree` and its presentation bridge remain reusable cocontinuous views.
The bounded-below canonical map is `Derived.Plus.pushforwardComparisonOf`; `(V_n)` enters only
the degreewise statements owned by `TopologyComparison.HigherDirectImage`.
-/

open CategoryTheory CategoryTheory.GrothendieckTopology
open scoped CategoryTheory.GrothendieckTopology

/- Lemma 21.30.3 (0EZA), canonical bounded-below direct-image comparison. -/

/- The canonical homology projection of the bounded-below comparison is kept separate from the
ordinary `rightDerived` degree presentation used by the source-facing bridge below. -/

/- The following is a supporting vanishing bridge.  It is not a second source-facing map; the
   canonical morphism remains `Derived.Plus.pushforwardComparisonHomologyAppOf`. -/

/- The proposition-level statement is retained as a source-compatible view.  Downstream code should
   use the canonical homology component together with its `IsIso` certificate below. -/

/- The cocontinuous slice presentation is a separate compatibility view; its pointwise right-Kan
   hypotheses are exposed by the owner rather than hidden in a chapter-local instance. -/

/- The canonical bounded-below homology arrow and its `(V_n)` invertibility certificate. -/

/- Canonical slice-site degree owner used by both source-facing statements. -/

end
