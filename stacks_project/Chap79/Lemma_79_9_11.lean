/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OnField.Dimension
import StacksCheckRecall

/-!
# Dimension of the stabilizer of a groupoid on a field

In Situation 79.9.2, if the source and target maps are locally of finite type,
then the algebraic-space dimension of the arrow space equals that of the
stabilizer group algebraic space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/- Lemma 79.9.11: in Situation 79.9.2, if `G.s` and `G.t` are locally of finite
type, then `dimension G.R.left = dimension G.stabilizer.X.left.left`. Here
`G.stabilizer` is the stabilizer group algebraic space given by the diagonal
pullback of `j = prod.lift G.t G.s`, i.e. the fibre product
`Spec (.of k) ×_{Δ, Spec (.of k) ×_B Spec (.of k), t × s} R`. -/

/- In Situation 79.9.2, if `G.s` and `G.t` are locally of finite type, then the
dimension of `G.R` at any point equals the dimension of the stabilizer group
algebraic space. -/

end AlgebraicGeometry.GroupoidAlgebraicSpace
