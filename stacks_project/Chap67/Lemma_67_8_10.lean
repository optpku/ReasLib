/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Permanence
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.8.10 (1): if `X` is quasi-compact and `Y` is quasi-separated, then `f` is
quasi-compact. -/

/- Lemma 67.8.10 (2): if `X` is quasi-compact and quasi-separated and `Y` is
quasi-separated, then `f` is quasi-compact and quasi-separated. -/

/- Lemma 67.8.10 (3): a fibre product of quasi-compact and quasi-separated algebraic
spaces is quasi-compact and quasi-separated. -/

end AlgebraicGeometry.AlgebraicSpace
