/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.K0.Support.Ring
import StacksCheckRecall

open CategoryTheory

universe u

variable {X Z : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ X)
  [AlgebraicGeometry.IsClosedImmersion i]

/- Remark 36.38.9 (1): the perfect derived `𝒪_X`-modules whose cohomology is
set-theoretically supported on the closed subscheme `Z` form a full subcategory. -/

/- Remark 36.38.9 (2): this supported-perfect object property is strictly full. -/

/- Remark 36.38.9 (3): the supported-perfect subcategory is triangulated. -/

/- Remark 36.38.9 (4): the supported-perfect subcategory is saturated under retracts. -/

/- Remark 36.38.9 (5): its zeroth triangulated Grothendieck group is
`K0WithSupport X (Set.range i.base)`. -/

/- Remark 36.38.9 (6): multiplication of generator classes is induced by derived tensor
product. -/

/- Remark 36.38.9 (7): supported perfect `K₀` has a canonical associative and commutative
multiplication, expressed by `NonUnitalCommRing`; no unit is required in general. -/

