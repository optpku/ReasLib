/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.List.GetD
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationMoments
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalComputation
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalInterpolationMoments
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Rational tables of interpolation moments

The tables give interpolation moments in the two function blocks at the
memory-six lower endpoint and the fourth certificate's upper endpoint. Rows
index interpolation sites with the origin first, and columns index paired
history coordinates in scalar order. The memory-six values are verified
against the weighted sums of position differences. The third certificate's
lower-endpoint data reuse the shared tables.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge
/-- Exact rational interpolation moments for block `.F`. Rows index the optional
coordinate with `none` first, and columns index the paired history coordinate `(i, a)`
at rank `2 * i + a`. -/
def literalMomentFData : List (List ℚ) := [
  [(1460443 / 100000000), (1460443 / 100000000), (668329 / 50000000), (-24757 / 20000000), (257641 / 100000000), (-1079017 / 100000000), (118427 / 50000000), (-20787 / 100000000), (127149 / 100000000), (-21941 / 20000000), (107557 / 100000000), (-2449 / 12500000), 0, (-107557 / 100000000)],
  [(-144557 / 3125000), (-144557 / 3125000), (2051439 / 100000000), (6677263 / 100000000), (469719 / 50000000), (-1112001 / 100000000), (214949 / 100000000), (-724489 / 100000000), (146383 / 100000000), (-34283 / 50000000), (106919 / 100000000), (-4933 / 12500000), 0, (-106919 / 100000000)],
  [(1240119 / 50000000), (1240119 / 50000000), (-5783051 / 100000000), (-8263289 / 100000000), (238363 / 100000000), (3010707 / 50000000), (339277 / 25000000), (223749 / 20000000), (14523 / 20000000), (-1284493 / 100000000), (165149 / 100000000), (46267 / 50000000), 0, (-165149 / 100000000)],
  [(231319 / 50000000), (231319 / 50000000), (697063 / 50000000), (29109 / 3125000), (-1346243 / 50000000), (-1021653 / 25000000), (9797 / 20000000), (2741471 / 100000000), (124047 / 50000000), (199109 / 100000000), (4611 / 20000000), (-225039 / 100000000), 0, (-4611 / 20000000)],
  [(11499 / 10000000), (11499 / 10000000), (609677 / 100000000), (494687 / 100000000), (40261 / 20000000), (-102093 / 25000000), (-1356327 / 100000000), (-12169 / 781250), (18991 / 100000000), (687659 / 50000000), (148111 / 100000000), (807 / 625000), 0, (-148111 / 100000000)],
  [(79063 / 50000000), (79063 / 50000000), (356593 / 100000000), (198467 / 100000000), (167921 / 50000000), (-20751 / 100000000), (69447 / 100000000), (-53279 / 20000000), (-552433 / 50000000), (-1174313 / 100000000), (10943 / 100000000), (1115809 / 100000000), 0, (-10943 / 100000000)],
  [(36459 / 100000000), (36459 / 100000000), (30407 / 25000000), (85169 / 100000000), (7321 / 10000000), (-24209 / 50000000), (267 / 200000), (6029 / 10000000), (3289 / 20000000), (-23411 / 20000000), (-449113 / 100000000), (-232779 / 50000000), 0, (449113 / 100000000)]
]

/-- Exact rational interpolation moments for block `.J`. Rows index the optional
coordinate with `none` first, and columns index the paired history coordinate `(i, a)`
at rank `2 * i + a`. -/
def literalMomentJData : List (List ℚ) := [
  [(435519 / 20000000), 0, (586061 / 50000000), 0, (33697 / 20000000), 0, (3479 / 5000000), 0, (2459 / 6250000), 0, (4929 / 25000000), 0, 0, 0],
  [(-12610581 / 50000000), 0, (5546507 / 25000000), 0, (31903 / 12500000), 0, (91667 / 100000000), 0, (23017 / 50000000), 0, (22901 / 100000000), 0, 0, 0],
  [(686059 / 50000000), 0, (-2445163 / 100000000), 0, (299843 / 100000000), 0, (163 / 160000), 0, (1289 / 2500000), 0, (2383 / 10000000), 0, 0, 0],
  [(668847 / 100000000), 0, (1435357 / 100000000), 0, (-263837 / 10000000), 0, (153361 / 100000000), 0, (51089 / 50000000), 0, (16357 / 50000000), 0, 0, 0],
  [(123919 / 50000000), 0, (464203 / 100000000), 0, (323939 / 50000000), 0, (-859183 / 50000000), 0, (27333 / 20000000), 0, (43409 / 50000000), 0, 0, 0],
  [(147529 / 100000000), 0, (14417 / 6250000), 0, (359011 / 100000000), 0, (2691 / 800000), 0, (-156687 / 12500000), 0, (77509 / 100000000), 0, 0, 0],
  [(112453 / 100000000), 0, (15829 / 12500000), 0, (6607 / 4000000), 0, (44551 / 20000000), 0, (134963 / 100000000), 0, (-840897 / 100000000), 0, 0, 0]
]

/-- Look up the exact rational interpolation moment for block `b`, optional coordinate `d`,
and paired history coordinate `i`. Rows start with `none` and continue in increasing
order of the present coordinates. A history pair `(j, a)` selects column `2 * j + a`.
An absent row is treated as empty, and an absent entry gives zero. -/
def literalMoment (b : Block) (d : Option (Fin 6)) (i : Fin 7 × Fin 2) : ℚ :=
  Computation.blockEntryOfRows literalMomentFData literalMomentJData b
    (Computation.optionIndex d).val (coordinateRank i)

generate_rational_lookups lookup_moment_F from literalMoment .F
  with_doc "The block `.F` interpolation moment at `{row}` and history coordinate `{column}`."

generate_rational_lookups lookup_moment_J from literalMoment .J
  with_doc "The block `.J` interpolation moment at `{row}` and history coordinate `{column}`."

/-- The rational moment table equals the sum of interpolation-position differences
weighted by the rational interpolation weights, for each block and coordinate. -/
theorem interpolationMoment_literalMu (b : Block) (d : Option (Fin 6))
    (i : Fin 7 × Fin 2) :
    MatrixAssembly.interpolationMoment literalMu b d i = literalMoment b d i := by
  revert b d i
  decide +kernel

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge
/-- Exact rational rows of the F-block moment table. The nine rows are ordered as
`none`, then `some 0` through `some 7`; the eighteen columns have paired history
coordinate `(i, a)` at rank `2 * i + a`. -/
def literalMomentFData : List (List ℚ) := [
  [(9518041 / 2000000000), (9518041 / 2000000000), (39249907 / 10000000000), (-4170149 / 5000000000), (5764587 / 5000000000), (-27720733 / 10000000000), (560599 / 625000000), (-255959 / 1000000000), (1656601 / 5000000000), (-2828191 / 5000000000), (2806457 / 10000000000), (-101349 / 2000000000), (462421 / 2000000000), (-30897 / 625000000), (1654639 / 10000000000), (-328733 / 5000000000), 0, (-1654639 / 10000000000)],
  [(-358353479 / 10000000000), (-358353479 / 10000000000), (91679689 / 5000000000), (541712857 / 10000000000), (12434501 / 1250000000), (-8388337 / 1000000000), (19957831 / 10000000000), (-79518177 / 10000000000), (11886793 / 10000000000), (-4035519 / 5000000000), (2241679 / 2500000000), (-2920077 / 10000000000), (1347541 / 5000000000), (-3135817 / 5000000000), (1287883 / 5000000000), (-29829 / 2500000000), 0, (-1287883 / 5000000000)],
  [(129253159 / 5000000000), (129253159 / 5000000000), (-485043419 / 10000000000), (-743549737 / 10000000000), (10856753 / 5000000000), (20270277 / 400000000), (135010903 / 10000000000), (113297397 / 10000000000), (610291 / 1000000000), (-128907993 / 10000000000), (3324497 / 2000000000), (420783 / 400000000), (59487 / 200000000), (-2729627 / 2000000000), (580519 / 2500000000), (-326137 / 5000000000), 0, (-580519 / 2500000000)],
  [(2828467 / 1000000000), (2828467 / 1000000000), (18585797 / 1000000000), (1575733 / 100000000), (-255404997 / 10000000000), (-441262967 / 10000000000), (13477 / 39062500), (258855109 / 10000000000), (1307481 / 1000000000), (4812349 / 5000000000), (737859 / 5000000000), (-2899773 / 2500000000), (2636849 / 10000000000), (1161131 / 10000000000), (1279041 / 10000000000), (-84863 / 625000000), 0, (-1279041 / 10000000000)],
  [(4141407 / 5000000000), (4141407 / 5000000000), (20740597 / 5000000000), (1659919 / 500000000), (5433509 / 2500000000), (-9873579 / 5000000000), (-19675809 / 2000000000), (-120113081 / 10000000000), (1600753 / 10000000000), (49989899 / 5000000000), (315297 / 312500000), (8488751 / 10000000000), (73127 / 1000000000), (-4679117 / 5000000000), (267851 / 1250000000), (705769 / 5000000000), 0, (-267851 / 1250000000)],
  [(7346803 / 10000000000), (7346803 / 10000000000), (8741093 / 5000000000), (10135383 / 10000000000), (13425579 / 5000000000), (2342243 / 2500000000), (3702403 / 10000000000), (-4629751 / 2000000000), (-67754531 / 10000000000), (-35728467 / 5000000000), (709911 / 10000000000), (34232221 / 5000000000), (814919 / 2000000000), (841171 / 2500000000), (42417 / 1000000000), (-146017 / 400000000), 0, (-42417 / 1000000000)],
  [(1115573 / 5000000000), (1115573 / 5000000000), (3474509 / 5000000000), (294867 / 625000000), (2204451 / 5000000000), (-635029 / 2500000000), (13508803 / 10000000000), (9099901 / 10000000000), (1555613 / 10000000000), (-1195319 / 1000000000), (-17941007 / 5000000000), (-37437627 / 10000000000), (393903 / 10000000000), (36275917 / 10000000000), (3569687 / 10000000000), (396973 / 1250000000), 0, (-3569687 / 10000000000)],
  [(2316783 / 10000000000), (2316783 / 10000000000), (3054029 / 10000000000), (368623 / 5000000000), (1296571 / 5000000000), (-460887 / 10000000000), (3649259 / 5000000000), (147043 / 312500000), (10993327 / 10000000000), (3694809 / 10000000000), (182893 / 2000000000), (-5039431 / 5000000000), (-6039809 / 2000000000), (-3111351 / 1000000000), (295731 / 10000000000), (3811847 / 1250000000), 0, (-295731 / 10000000000)],
  [(131929 / 1000000000), (131929 / 1000000000), (2567171 / 5000000000), (953763 / 2500000000), (854577 / 5000000000), (-856297 / 2500000000), (144847 / 625000000), (304199 / 5000000000), (264467 / 1250000000), (-25227 / 1250000000), (3012491 / 10000000000), (179351 / 2000000000), (426857 / 10000000000), (-1292817 / 5000000000), (-9175923 / 5000000000), (-18778703 / 10000000000), 0, (9175923 / 5000000000)]
]

/-- Exact rational rows of the J-block moment table. The nine rows are ordered as
`none`, then `some 0` through `some 7`; the eighteen columns have paired history
coordinate `(i, a)` at rank `2 * i + a`. -/
def literalMomentJData : List (List ℚ) := [
  [(4326947 / 625000000), 0, (37033231 / 10000000000), 0, (5839469 / 10000000000), 0, (3399561 / 10000000000), 0, (759519 / 5000000000), 0, (872253 / 10000000000), 0, (587473 / 10000000000), 0, (314607 / 10000000000), 0, 0, 0],
  [(-626958093 / 2500000000), 0, (240986331 / 1000000000), 0, (14117083 / 10000000000), 0, (6259387 / 10000000000), 0, (1157311 / 5000000000), 0, (317133 / 2500000000), 0, (161689 / 2000000000), 0, (222713 / 5000000000), 0, 0, 0],
  [(11719417 / 1250000000), 0, (-70198793 / 5000000000), 0, (268571 / 156250000), 0, (1422527 / 2000000000), 0, (1275887 / 5000000000), 0, (326769 / 2500000000), 0, (835887 / 10000000000), 0, (448951 / 10000000000), 0, 0, 0],
  [(1097327 / 250000000), 0, (123753901 / 10000000000), 0, (-198201129 / 10000000000), 0, (636761 / 500000000), 0, (492869 / 1000000000), 0, (69169 / 400000000), 0, (104469 / 1000000000), 0, (522271 / 10000000000), 0, 0, 0],
  [(18645401 / 10000000000), 0, (35015491 / 10000000000), 0, (61237089 / 10000000000), 0, (-66858187 / 5000000000), 0, (3331729 / 5000000000), 0, (652497 / 2000000000), 0, (668081 / 5000000000), 0, (330813 / 5000000000), 0, 0, 0],
  [(9381941 / 10000000000), 0, (13526587 / 10000000000), 0, (16323723 / 5000000000), 0, (27963709 / 10000000000), 0, (-97030181 / 10000000000), 0, (2111977 / 5000000000), 0, (1556717 / 5000000000), 0, (443667 / 5000000000), 0, 0, 0],
  [(6851531 / 10000000000), 0, (7809059 / 10000000000), 0, (13344619 / 10000000000), 0, (9205431 / 5000000000), 0, (2320319 / 1250000000), 0, (-37846049 / 5000000000), 0, (1902119 / 5000000000), 0, (2651329 / 10000000000), 0, 0, 0],
  [(2135293 / 5000000000), 0, (1450597 / 2500000000), 0, (6040881 / 10000000000), 0, (9999797 / 10000000000), 0, (6096983 / 5000000000), 0, (14604877 / 10000000000), 0, (-60456169 / 10000000000), 0, (4573049 / 10000000000), 0, 0, 0],
  [(889883 / 10000000000), 0, (60037 / 625000000), 0, (68801 / 625000000), 0, (1151709 / 10000000000), 0, (1612829 / 10000000000), 0, (875977 / 5000000000), 0, (1127949 / 5000000000), 0, (-10506209 / 10000000000), 0, 0, 0]
]

/-- Reads the rational moment for block `b`, optional destination `d`, and paired history
coordinate `i`. Rows start with `none` followed by the destinations in order, and
column `2 * i.1 + i.2` represents `i`. Missing rows or entries give zero. -/
def literalMoment (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) : ℚ :=
  Computation.blockEntryOfRows literalMomentFData literalMomentJData b
    (Computation.optionIndex d).val (coordinateRank i)

generate_rational_lookups lookup_moment_F from literalMoment .F
  with_doc "The block `.F` interpolation moment at `{row}` and history coordinate `{column}`."

generate_rational_lookups lookup_moment_J from literalMoment .J
  with_doc "The block `.J` interpolation moment at `{row}` and history coordinate `{column}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge
/-- Exact rational interpolation moments for block `.F` in the memory-eight
lower-endpoint certificate. Rows are ordered by `none`, then `some 0` through
`some 7`. The history coordinate `(i, a)` is stored in column `2 * i + a`. -/
def literalMomentFData : List (List ℚ) :=
  CaseThree.Upper.MatrixBridge.literalMomentFData

/-- Exact rational interpolation moments for block `.J` in the memory-eight
lower-endpoint certificate. Rows are ordered by `none`, then `some 0` through
`some 7`. The history coordinate `(i, a)` is stored in column `2 * i + a`. -/
def literalMomentJData : List (List ℚ) :=
  CaseThree.Upper.MatrixBridge.literalMomentJData

/-- Look up the exact rational interpolation moment in the table selected by block `b`.
The optional coordinate `d` selects the row (`none` first), and the rank of the paired
history coordinate `i` selects the column. A missing row defaults to the empty list,
and a missing entry defaults to zero. -/
def literalMoment (b : Block) (d : Option (Fin 8)) (i : Fin 9 × Fin 2) : ℚ :=
  Computation.blockEntryOfRows literalMomentFData literalMomentJData b
    (Computation.optionIndex d).val (coordinateRank i)

generate_rational_lookups lookup_moment_F from literalMoment .F
  with_doc "The block `.F` interpolation moment at `{row}` and history coordinate `{column}`."

generate_rational_lookups lookup_moment_J from literalMoment .J
  with_doc "The block `.J` interpolation moment at `{row}` and history coordinate `{column}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge
