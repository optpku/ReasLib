/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeCupProduct

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/- Lemma 50.5.1 (1): the cup product on `H^*_{Hodge}(X/S)`, whose component
`H^i(X, Ω^a_{X/S}) ⊗ H^j(X, Ω^b_{X/S})` lands in
`H^(i+j)(X, Ω^(a+b)_{X/S})`, is associative. -/

/- Lemma 50.5.1 (2): the cup product on `H^*_{Hodge}(X/S)` is graded
commutative for the total degree `a + i` on `H^i(X, Ω^a_{X/S})`. -/

end AlgebraicGeometry.Scheme.DeRham
