/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiberComparison
public import stacks_project.Chap39.Lemma_39_13_4_Groupoid

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 40.7.1 (1): source fibres of arrows with the same target become isomorphic over a
common residue-field extension. -/

/- Lemma 40.7.1 (2): the fibre isomorphism can carry a point over `r` to a point over `r'`. -/

/- Lemma 40.7.1 (3): when the source and target maps are flat, their germs at arrows with a
common target are flat locally on the base isomorphic. The comparison is between selected-point
germs of Scheme fibre products over a common base germ. -/

/- Lemma 40.7.1 (4): for any non-Zariski standard topology, source-map germs at arrows with a
common target are locally on the base isomorphic when both structure maps have the topology's
defining property, with the same selected-point Scheme fibre-product convention. -/

end AlgebraicGeometry
