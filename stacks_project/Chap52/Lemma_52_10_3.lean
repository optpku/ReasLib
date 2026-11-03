/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation.Transport
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.AlgebraizationSituation.Hypotheses

open CategoryTheory
open Ideal.LocalCohomology

universe u v

/- Lemma 52.10.3 (1): shrinking a specialization-stable subset preserves the
algebraization situation. -/

/- Lemma 52.10.3 (2): localization carries an algebraization situation to the
localized ring, mapped ideal, localized module, and inverse-image support. -/

/- Lemma 52.10.3 (3): I-adic completion carries an algebraization situation
to the completed ring, mapped ideal, completed module, and inverse-image support. -/

/- Lemma 52.10.3 (4): under the Jacobson-radical hypothesis, the dimension and
depth assumptions required by Lemma 52.8.2 follow for `I` and `a`. -/

/- Lemma 52.10.3 (5): with the same Jacobson-radical hypothesis, the strict
depth condition needed by Lemma 52.8.4 also follows. -/

/- Lemma 52.10.3 (6): when `A` is `I`-adically complete, the hypotheses of
Lemma 52.8.5 other than its possible condition (5) are available. -/

/- Lemma 52.10.3 (7): in the local case with maximal ideal `a`, the hypotheses
of Lemma 52.9.2 are satisfied. -/

/- Lemma 52.10.3 (8): in the local case with maximal ideal `a`, the strict
depth hypotheses of Lemma 52.9.4 are satisfied as well. -/

/- Lemma 52.10.3 (9): in the local `I`-adically complete case, the dimension
and depth hypotheses of Lemma 52.9.5 are satisfied. -/

