/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

/- Local erratum for tag 0C8F, approved 2026-10-01: the right endpoint bound is
   m₄ ≤ 2m₅, correcting the printed m₃ ≤ 2m₅. No hypotheses are added.
   The uploaded source remains unchanged; evidence is in local-error-records/0C8F. -/

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedSix

/- Lemma 55.5.10: six distinct `(-2)`-indices forming the specified forked chain
in a numerical type with more than six indices have the displayed common weight,
intersection matrix, and multiplicity inequalities, with the right endpoint bound
m₄ ≤ 2m₅ as recorded in the approved local erratum. -/

