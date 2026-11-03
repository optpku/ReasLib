/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineConic
public import ReasLib.AlgebraicGeometry.Scheme.CubicNoSection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

/- Remark 111.34.4 (1): Exercise 111.34.3 is a special case of Tsen's theorem.
The conic defined by `A + B * x ^ 2 + C * y ^ 2`, with all three coefficients
nonzero, has a section over some nonempty open of Spec (Polynomial ℂ). -/

/- Remark 111.34.4 (2): Exercise 111.34.5 shows that the method is limited to
low-degree equations (conics when the base and fibre have dimension 1).
The displayed cubic `1 + t * x ^ 3 + t ^ 2 * y ^ 3` has no section over a
nonempty open of the base. This illustrates the limitation of the method,
not the failure of every higher-degree equation to admit a section. -/

