/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.Existence

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

/- Proposition 37.67.3 (1): an admissible span has a pushout in the category of schemes. -/

/- Proposition 37.67.3 (2): the canonical pushout square of an admissible span is also a
fibre square. -/

/- Proposition 37.67.3 (3): the canonical morphism from `X` to the pushout is integral. -/

/- Proposition 37.67.3 (4): the canonical morphism from `Y` to the pushout is a closed
immersion. -/

/- Proposition 37.67.3 (5): the structure sheaf on the pushout is the canonical pullback
of the pushed-forward structure sheaves on `Y` and `X` over `Z`. -/

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
