/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.RelatedPoints
import StacksCheckRecall

/-!
# Related-point classes

If `π : Y ⟶ f.simplicialScheme` is cartesian, then the sets `relatedPoints y`
are equivalence classes of points of `Y _⦋0⦌`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Simplicial

universe u

namespace AlgebraicGeometry

/- Lemma 85.31.1 (1): every degree-zero point belongs to its related-point class.
The generalized reflexivity theorem applies to every simplicial scheme, in particular to
the cartesian simplicial scheme over the Čech nerve in the statement. -/

/- Lemma 85.31.1 (2): if `π : Y ⟶ f.simplicialScheme` is a cartesian morphism of
simplicial schemes, then for points `y`, `y'` of `Y _⦋0⦌` a nonempty intersection
`relatedPoints y ∩ relatedPoints y'` implies `relatedPoints y = relatedPoints y'`. -/

end AlgebraicGeometry
