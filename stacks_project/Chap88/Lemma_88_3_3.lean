/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.NaiveCotangent.Limit
import StacksCheckRecall

/-!
# Lemma 88.3.3

The ordinary reductions of the completed naive cotangent complex and the stage
naive cotangent complexes are strictly pro-isomorphic. The completed complex
is a homotopy limit of the stage-derived system.
-/

@[expose] public section

open CategoryTheory Algebra.NaiveCotangent.Adic

universe u

variable {A B ι : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B] [Fintype ι]
variable (I : Ideal A) [Algebra.TopologicallyFiniteType I B]
variable (P : Presentation A B I ι)

/- Lemma 88.3.3: complex-level comparison. -/

/- Lemma 88.3.3: completeness of the ordinary reduction tower. -/

/- Lemma 88.3.3 (1): strict isomorphism of the two pro-objects in D(B). -/

/- Lemma 88.3.3: invertibility of the derived comparison representative. -/

/- Lemma 88.3.3 (2): the completed complex is the derived inverse limit. -/

