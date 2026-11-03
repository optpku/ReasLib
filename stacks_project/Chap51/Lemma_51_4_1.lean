/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.Characterization
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory AlgebraicGeometry.Scheme.Modules

universe u

namespace Ideal.LocalCohomology

/- Lemma 51.4.1 (1): the local-cohomological dimension bound is characterized by
   modulewise vanishing and by the geometry of the zero locus or its complement. -/

/- Lemma 51.4.1 (2): the negative-one bound is equivalent to an empty zero locus. -/

/- Lemma 51.4.1 (3): the zero bound is equivalent to a clopen zero locus. -/

/- Lemma 51.4.1 (4): a positive bound is equivalent to complement cohomology vanishing. -/

end Ideal.LocalCohomology
