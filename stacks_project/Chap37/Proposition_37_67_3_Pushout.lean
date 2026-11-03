/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan.Existence

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan

/- An admissible span of schemes over a fixed base has a pushout in the category of
schemes. -/

/- The canonical pushout square of an admissible span is also a pullback square. -/

/- The canonical morphism from the first target of an admissible span to its pushout is
integral. -/

/- The canonical morphism from the second target of an admissible span to its pushout is
a closed immersion. -/

/- The structure sheaf on the pushout of an admissible span is the sectionwise pullback
of the pushed-forward structure sheaves on its three other vertices. -/

end AlgebraicGeometry.Scheme.Pushout.IsAdmissibleSpan
