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
# First-kind Chebyshev recurrence at indices 463 through 478

This module verifies `T_{n+2} = 2 X T_{n+1} - T_n` in the degree-512 coefficient
table for `n` from 463 through 478. With coefficients in ascending order,
prefixing a zero to the doubled row implements multiplication by `2 X` on the
original row, and zero-padded addition of the negated starting row implements
subtraction.
-/

public section

namespace Polynomial.Chebyshev

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- For starting degrees 463 through 478, the row two degrees later in the
degree-512 first-kind Chebyshev tree is the zero-padded sum of twice the next row
prefixed with a zero and the negated starting row. Each row lists integer coefficients
in ascending order of powers. -/
theorem tree512_recurrence_463_to_478 : ∀ i : Fin 16,
    _root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 463 + 2) =
      _root_.Polynomial.Int.add
        (0 :: _root_.Polynomial.Int.scale 2
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 463 + 1)))
        (_root_.Polynomial.Int.scale (-1)
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 463))) := by
  decide +kernel

end Polynomial.Chebyshev
