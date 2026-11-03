/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cech.StandardCover

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.SmallStandardTopology
  CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/-! Lemma 59.22.1: finite standard affine coverings may be replaced by their
coproduct singleton, with the corresponding Čech comparison statements. -/

/- Lemma 59.22.1 (1): the coproduct of a finite standard affine covering is affine. -/

/- Lemma 59.22.1 (2): the coproduct singleton of a finite standard affine covering is fpqc. -/

/- Lemma 59.22.1 (3): away from the Zariski topology, the coproduct singleton is also a
standard covering. -/

/- Lemma 59.22.1 (4): the finite-family and coproduct-singleton Čech complexes agree on the
big standard site. -/

/- Lemma 59.22.1 (5): the finite-family and coproduct-singleton Čech complexes agree on the
small étale site. -/

end AlgebraicGeometry
