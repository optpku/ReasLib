module

public import ReasLib.Algebra.Polynomial.ChebyshevTree512
import Mathlib.Data.Fintype.Fin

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
