/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Coherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open scoped CartesianClosed CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

/- Lemma 36.11.6 (1): a perfect derived module on a Noetherian scheme has coherent
cohomology and is bounded. -/

/- Lemma 36.11.6 (2): derived tensoring a complex with coherent cohomology by a
perfect complex preserves coherent cohomology. -/

/- Lemma 36.11.6 (3): derived internal Hom from a perfect complex to a complex with
coherent cohomology has coherent cohomology. -/

/- Lemma 36.11.6 (4): derived tensoring a bounded complex with coherent cohomology by
a perfect complex preserves bounded coherent cohomology. -/

/- Lemma 36.11.6 (5): derived internal Hom from a perfect complex to a bounded complex
with coherent cohomology has bounded coherent cohomology. -/

/- Lemma 36.11.6 (6): derived tensoring a bounded-below complex with coherent
cohomology by a perfect complex preserves bounded-below coherent cohomology. -/

/- Lemma 36.11.6 (7): derived internal Hom from a perfect complex to a bounded-below
complex with coherent cohomology has bounded-below coherent cohomology. -/

/- Lemma 36.11.6 (8): derived tensoring a bounded-above complex with coherent
cohomology by a perfect complex preserves bounded-above coherent cohomology. -/

/- Lemma 36.11.6 (9): derived internal Hom from a perfect complex to a bounded-above
complex with coherent cohomology has bounded-above coherent cohomology. -/

