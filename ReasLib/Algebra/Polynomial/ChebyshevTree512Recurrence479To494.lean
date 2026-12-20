/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.ChebyshevTree512
import Mathlib.Data.Fintype.Fin

/-!
# First-kind Chebyshev recurrence for starting degrees 479 through 494

The coefficient rows in the degree-512 lookup tree satisfy
`T_(n+2) = 2 * X * T_(n+1) - T_n` for `479 ≤ n ≤ 494`. The lists store
coefficients in ascending order of powers, so prepending a zero shifts a row by
one power of `X`. The coefficient addition pads the shorter list with zeros.
-/

public section

namespace Polynomial.Chebyshev

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- For starting degrees 479 through 494, the row two degrees later in the
degree-512 first-kind Chebyshev tree is the zero-padded sum of twice the next row
prefixed with a zero and the negated starting row. Each row lists integer coefficients
in ascending order of powers. -/
theorem tree512_recurrence_479_to_494 : ∀ i : Fin 16,
    _root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 479 + 2) =
      _root_.Polynomial.Int.add
        (0 :: _root_.Polynomial.Int.scale 2
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 479 + 1)))
        (_root_.Polynomial.Int.scale (-1)
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 479))) := by
  decide +kernel

end Polynomial.Chebyshev
