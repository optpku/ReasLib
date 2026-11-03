/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.TensorProduct
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

/- Lemma 47.9.5 (1): local cohomology of a derived tensor product is isomorphic
to tensoring the first factor with the local cohomology of the second. -/

/- Lemma 47.9.5 (2): local cohomology of a derived tensor product is isomorphic
to tensoring the local cohomology of the first factor with the second. -/

/- Lemma 47.9.5 (3): applying local cohomology to both factors before taking
their derived tensor product does not change the local cohomology of the product. -/

/- The isomorphisms above are inverse to the canonical comparisons obtained by tensoring the
counit of the adjunction and lifting through it. -/

/- Lemma 47.9.5 (4): if either factor has `I`-power-torsion cohomology, then
their derived tensor product also has `I`-power-torsion cohomology. -/

end CategoryTheory.DerivedCategory.LocalCohomology
