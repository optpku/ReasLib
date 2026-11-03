/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/- Remark 59.23.4 (1): scheme cohomology of the structure sheaf is identified
with additive cohomology on the big fppf site, also denoted H^p_fppf(X, O_X). -/

/- Remark 59.23.4 (2): scheme cohomology of the structure sheaf is identified
with additive cohomology on the big étale site. -/

/- Remark 59.23.4 (3): scheme cohomology of the structure sheaf is identified
with additive cohomology on the big Zariski site. -/

end AlgebraicGeometry.Scheme
