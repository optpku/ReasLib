/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Pretriangulated.Triangle.Special
import StacksCheckRecall

@[expose] public section

/-!
# Remark 13.4.4

The reusable owner is the neutral special-triangle API.  Covariant Hom
exactness is represented by `Triangle.IsSpecial`; the contravariant statement
is its canonical opposite-category view `Triangle.IsCoSpecial`.
-/

/- Remark 13.4.4 (1): special triangles have all shifted covariant Hom
exactness pairs. -/
@[stacks 09WA] #check @CategoryTheory.Pretriangulated.Triangle.IsSpecial

/- Remark 13.4.4 (2): co-special triangles are the opposite-category special
triangles. -/
@[stacks 09WA] #check @CategoryTheory.Pretriangulated.Triangle.IsCoSpecial

/- Remark 13.4.4 (3): the outer-isomorphism criterion for special triangles. -/

/- Remark 13.4.4 (4): the first-two-isomorphisms criterion for special triangles. -/

/- Remark 13.4.4 (5): the last-two-isomorphisms criterion for special triangles. -/

/- Remark 13.4.4 (6): the outer-isomorphism criterion for co-special triangles. -/

/- Remark 13.4.4 (7): the first-two-isomorphisms criterion for co-special triangles. -/

/- Remark 13.4.4 (8): the last-two-isomorphisms criterion for co-special triangles. -/

/- Remark 13.4.4 (9): distinguished triangles are special. -/

/- Remark 13.4.4 (10): distinguished triangles are co-special. -/

end
