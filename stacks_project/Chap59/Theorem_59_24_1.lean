/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Cohomology

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme

/- Theorem 59.24.1 (1): for a scheme `X`, first cohomology of the units sheaf on
 the big fppf site is canonically identified with first cohomology on the big syntomic site. -/

/- Theorem 59.24.1 (2): for a scheme `X`, first cohomology on the big syntomic site
 is canonically identified with first cohomology on the big smooth site. -/

/- Theorem 59.24.1 (3): for a scheme `X`, first cohomology on the big smooth site
 is canonically identified with first cohomology on the big étale site. -/

/- Theorem 59.24.1 (4): for a scheme `X`, first cohomology on the big étale site
 is canonically identified with first cohomology on the big Zariski site. -/

/- Theorem 59.24.1 (5): for a scheme `X`, first cohomology on the big Zariski site
 is canonically identified with the scheme Picard group. -/

/- Theorem 59.24.1 (6): for a scheme `X`, the scheme Picard group is canonically
 identified with first cohomology of the units sheaf of its structure sheaf. -/

end AlgebraicGeometry.Scheme
