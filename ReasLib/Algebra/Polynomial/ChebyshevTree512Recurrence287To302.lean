module

public import ReasLib.Algebra.Polynomial.ChebyshevTree512
import Mathlib.Data.Fintype.Fin

public section

namespace Polynomial.Chebyshev

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- For each starting degree 287 through 302, the degree-two-later row of the first-kind
Chebyshev tree equals the zero-padded sum of twice the next row prefixed with a zero and
the negated starting row. Each row lists integer coefficients in ascending order of powers. -/
theorem tree512_recurrence_287_to_302 : ∀ i : Fin 16,
    _root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 287 + 2) =
      _root_.Polynomial.Int.add
        (0 :: _root_.Polynomial.Int.scale 2
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 287 + 1)))
        (_root_.Polynomial.Int.scale (-1)
          (_root_.ADMM.UnitCircle.LowerCertificate.FirstKind512.tree.get (i.val + 287))) := by
  decide +kernel

end Polynomial.Chebyshev
