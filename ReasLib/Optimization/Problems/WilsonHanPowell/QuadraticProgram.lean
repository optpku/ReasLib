module

public import ReasLib.Optimization.Problems.WilsonHanPowell
public import ReasLib.Optimization.Problems.QuadraticProgram

@[expose] public section

noncomputable section

namespace ReasLib.Optimization.WilsonHanPowellSubproblem

variable {n me mi : ℕ}

/-- A symmetric Wilson–Han–Powell model defines a quadratic program with right-hand sides `-ceq` and `-cineq`, so that the source constraints
`Aeq.mulVec d + ceq = 0` and `0 ≤ Aineq.mulVec d + cineq` become
`Aeq.mulVec x = -ceq` and `-cineq ≤ Aineq.mulVec x`. -/
abbrev toQuadraticProgram
    (P : WilsonHanPowellSubproblem n me mi) (hB : P.B.IsSymm) :
    QuadraticProgram n me mi where
  G := P.B
  hG_symm := hB
  g := WithLp.toLp 2 P.g
  Aeq := P.Aeq
  beq := WithLp.toLp 2 (-P.ceq)
  Aineq := P.Aineq
  bineq := WithLp.toLp 2 (-P.cineq)

end ReasLib.Optimization.WilsonHanPowellSubproblem
