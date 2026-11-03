/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.RingTheory.Kaehler.PolynomialQuotient.DeterminantComparison

open CategoryTheory
open scoped KaehlerDifferential Module.Determinant TensorProduct

noncomputable section

universe u

/- Remark 50.18.3: for a quasi-finite square polynomial quotient, the canonical
maps from absolute differential forms to base forms tensored with the determinant
of the naive cotangent complex. -/

/- Remark 50.18.3: a quasi-finite square polynomial quotient is a relative
global complete intersection over its coefficient ring. -/

/- Remark 50.18.3: the displayed relation classes form a basis of the conormal
module of the square presentation. -/

/- Remark 50.18.3: the displayed relation classes are linearly independent in
the conormal module of the square presentation. -/

/- Remark 50.18.3: the displayed relation classes span the conormal module of
the square presentation. -/

/- Remark 50.18.3: in degree zero, the comparison sends the exterior unit to
the discriminant of the two-term conormal complex. -/

/- Remark 50.18.3: the comparison maps commute with left exterior
multiplication by absolute forms pulled back from the coefficient ring. -/

/- Remark 50.18.3: composing the comparison with base change on absolute forms
is tensor multiplication by the discriminant of the two-term conormal complex. -/

