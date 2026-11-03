/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.LocalizedChern.Extension

open CategoryTheory AlgebraicGeometry

universe u

/- Remark 42.50.5: In Situation 42.50.1 it would have been more natural to replace
assumption (3) with the assumption that the Chern classes of E are defined.
Combining Lemmas 42.50.2 and 42.50.4 with the envelope descent of Lemma 42.35.6
extends the definition to this slightly more general case. The unique-existence
statement records this extendibility for both restriction modes; the source
defers an explicit construction until it is needed. -/

