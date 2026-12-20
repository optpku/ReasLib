/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.ChebyshevTree
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees257To272
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees273To288
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees289To304
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees305To320
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees321To336
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees337To352
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees353To368
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees369To384
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees385To400
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees401To416
public import ReasLib.Algebra.Polynomial.ChebyshevRows.Degrees417To432
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees433To448
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees449To464
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees465To480
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees481To496
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.ChebyshevRows.Degrees497To512

/-!
# First-kind Chebyshev coefficient lookup through degree 512

`extraTree` stores the integer coefficient lists for degrees 257 through 512 in a
balanced lookup tree. The coefficients are ordered by ascending powers of the variable.
The extended `tree` puts the original table for degrees 0 through 256 on its left,
and `tree_get_initial` shows that lookup at every index in that range agrees with
the original tree.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.FirstKind512

/-- The balanced lookup subtree for the integer coefficient lists of first-kind Chebyshev
polynomials of degrees 257 through 512, with coefficients in ascending order of powers. -/
def extraTree : LookupTree (List ℤ) :=
  (.node 128
    (.node 64
      (.node 32
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow257) (.leaf Data.chebyshevRow258))
                (.node 1 (.leaf Data.chebyshevRow259) (.leaf Data.chebyshevRow260)))
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow261) (.leaf Data.chebyshevRow262))
                (.node 1 (.leaf Data.chebyshevRow263) (.leaf Data.chebyshevRow264))))
            (.node 4
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow265) (.leaf Data.chebyshevRow266))
                (.node 1 (.leaf Data.chebyshevRow267) (.leaf Data.chebyshevRow268)))
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow269) (.leaf Data.chebyshevRow270))
                (.node 1 (.leaf Data.chebyshevRow271) (.leaf Data.chebyshevRow272)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row273) (.leaf row274))
                (.node 1 (.leaf row275) (.leaf row276)))
              (.node 2
                (.node 1 (.leaf row277) (.leaf row278))
                (.node 1 (.leaf row279) (.leaf row280))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row281) (.leaf row282))
                (.node 1 (.leaf row283) (.leaf row284)))
              (.node 2
                (.node 1 (.leaf row285) (.leaf row286))
                (.node 1 (.leaf row287) (.leaf row288))))))
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row289) (.leaf row290))
                (.node 1 (.leaf row291) (.leaf row292)))
              (.node 2
                (.node 1 (.leaf row293) (.leaf row294))
                (.node 1 (.leaf row295) (.leaf row296))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row297) (.leaf row298))
                (.node 1 (.leaf row299) (.leaf row300)))
              (.node 2
                (.node 1 (.leaf row301) (.leaf row302))
                (.node 1 (.leaf row303) (.leaf row304)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow305) (.leaf Data.chebyshevRow306))
                (.node 1 (.leaf Data.chebyshevRow307) (.leaf Data.chebyshevRow308)))
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow309) (.leaf Data.chebyshevRow310))
                (.node 1 (.leaf Data.chebyshevRow311) (.leaf Data.chebyshevRow312))))
            (.node 4
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow313) (.leaf Data.chebyshevRow314))
                (.node 1 (.leaf Data.chebyshevRow315) (.leaf Data.chebyshevRow316)))
              (.node 2
                (.node 1 (.leaf Data.chebyshevRow317) (.leaf Data.chebyshevRow318))
                (.node 1 (.leaf Data.chebyshevRow319) (.leaf Data.chebyshevRow320)))))))
      (.node 32
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row321) (.leaf row322))
                (.node 1 (.leaf row323) (.leaf row324)))
              (.node 2
                (.node 1 (.leaf row325) (.leaf row326))
                (.node 1 (.leaf row327) (.leaf row328))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row329) (.leaf row330))
                (.node 1 (.leaf row331) (.leaf row332)))
              (.node 2
                (.node 1 (.leaf row333) (.leaf row334))
                (.node 1 (.leaf row335) (.leaf row336)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row337) (.leaf row338))
                (.node 1 (.leaf row339) (.leaf row340)))
              (.node 2
                (.node 1 (.leaf row341) (.leaf row342))
                (.node 1 (.leaf row343) (.leaf row344))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row345) (.leaf row346))
                (.node 1 (.leaf row347) (.leaf row348)))
              (.node 2
                (.node 1 (.leaf row349) (.leaf row350))
                (.node 1 (.leaf row351) (.leaf row352))))))
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row353) (.leaf row354))
                (.node 1 (.leaf row355) (.leaf row356)))
              (.node 2
                (.node 1 (.leaf row357) (.leaf row358))
                (.node 1 (.leaf row359) (.leaf row360))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row361) (.leaf row362))
                (.node 1 (.leaf row363) (.leaf row364)))
              (.node 2
                (.node 1 (.leaf row365) (.leaf row366))
                (.node 1 (.leaf row367) (.leaf row368)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row369) (.leaf row370))
                (.node 1 (.leaf row371) (.leaf row372)))
              (.node 2
                (.node 1 (.leaf row373) (.leaf row374))
                (.node 1 (.leaf row375) (.leaf row376))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row377) (.leaf row378))
                (.node 1 (.leaf row379) (.leaf row380)))
              (.node 2
                (.node 1 (.leaf row381) (.leaf row382))
                (.node 1 (.leaf row383) (.leaf row384))))))))
    (.node 64
      (.node 32
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row385) (.leaf row386))
                (.node 1 (.leaf row387) (.leaf row388)))
              (.node 2
                (.node 1 (.leaf row389) (.leaf row390))
                (.node 1 (.leaf row391) (.leaf row392))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row393) (.leaf row394))
                (.node 1 (.leaf row395) (.leaf row396)))
              (.node 2
                (.node 1 (.leaf row397) (.leaf row398))
                (.node 1 (.leaf row399) (.leaf row400)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row401) (.leaf row402))
                (.node 1 (.leaf row403) (.leaf row404)))
              (.node 2
                (.node 1 (.leaf row405) (.leaf row406))
                (.node 1 (.leaf row407) (.leaf row408))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row409) (.leaf row410))
                (.node 1 (.leaf row411) (.leaf row412)))
              (.node 2
                (.node 1 (.leaf row413) (.leaf row414))
                (.node 1 (.leaf row415) (.leaf row416))))))
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row417) (.leaf row418))
                (.node 1 (.leaf row419) (.leaf row420)))
              (.node 2
                (.node 1 (.leaf row421) (.leaf row422))
                (.node 1 (.leaf row423) (.leaf row424))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row425) (.leaf row426))
                (.node 1 (.leaf row427) (.leaf row428)))
              (.node 2
                (.node 1 (.leaf row429) (.leaf row430))
                (.node 1 (.leaf row431) (.leaf row432)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row433) (.leaf row434))
                (.node 1 (.leaf row435) (.leaf row436)))
              (.node 2
                (.node 1 (.leaf row437) (.leaf row438))
                (.node 1 (.leaf row439) (.leaf row440))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row441) (.leaf row442))
                (.node 1 (.leaf row443) (.leaf row444)))
              (.node 2
                (.node 1 (.leaf row445) (.leaf row446))
                (.node 1 (.leaf row447) (.leaf row448)))))))
      (.node 32
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row449) (.leaf row450))
                (.node 1 (.leaf row451) (.leaf row452)))
              (.node 2
                (.node 1 (.leaf row453) (.leaf row454))
                (.node 1 (.leaf row455) (.leaf row456))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row457) (.leaf row458))
                (.node 1 (.leaf row459) (.leaf row460)))
              (.node 2
                (.node 1 (.leaf row461) (.leaf row462))
                (.node 1 (.leaf row463) (.leaf row464)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row465) (.leaf row466))
                (.node 1 (.leaf row467) (.leaf row468)))
              (.node 2
                (.node 1 (.leaf row469) (.leaf row470))
                (.node 1 (.leaf row471) (.leaf row472))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row473) (.leaf row474))
                (.node 1 (.leaf row475) (.leaf row476)))
              (.node 2
                (.node 1 (.leaf row477) (.leaf row478))
                (.node 1 (.leaf row479) (.leaf row480))))))
        (.node 16
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row481) (.leaf row482))
                (.node 1 (.leaf row483) (.leaf row484)))
              (.node 2
                (.node 1 (.leaf row485) (.leaf row486))
                (.node 1 (.leaf row487) (.leaf row488))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row489) (.leaf row490))
                (.node 1 (.leaf row491) (.leaf row492)))
              (.node 2
                (.node 1 (.leaf row493) (.leaf row494))
                (.node 1 (.leaf row495) (.leaf row496)))))
          (.node 8
            (.node 4
              (.node 2
                (.node 1 (.leaf row497) (.leaf row498))
                (.node 1 (.leaf row499) (.leaf row500)))
              (.node 2
                (.node 1 (.leaf row501) (.leaf row502))
                (.node 1 (.leaf row503) (.leaf row504))))
            (.node 4
              (.node 2
                (.node 1 (.leaf row505) (.leaf row506))
                (.node 1 (.leaf row507) (.leaf row508)))
              (.node 2
                (.node 1 (.leaf row509) (.leaf row510))
                (.node 1 (.leaf row511) (.leaf row512)))))))))

/-- The lookup tree of integer coefficient lists for first-kind Chebyshev polynomials of degrees
0 through 512. The root splits at 257, using the initial coefficient tree on the left. -/
def tree : LookupTree (List ℤ) := .node 257 Data.chebyshevTree extraTree

/-- At every natural index at most 256, the extended coefficient tree agrees with the initial tree. -/
theorem tree_get_initial {m : ℕ} (hm : m ≤ 256) :
    tree.get m = Data.chebyshevTree.get m := by
  change (if m < 257 then Data.chebyshevTree.get m else extraTree.get (m - 257)) = _
  rw [ite_eq_left (Nat.lt_succ_of_le hm)]

end ADMM.UnitCircle.LowerCertificate.FirstKind512
