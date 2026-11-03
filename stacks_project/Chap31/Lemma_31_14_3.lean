/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Sum.Restriction
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

/- Lemma 31.14.3: if `D ⊆ D'` are effective Cartier divisors on `X` and `D' = D + C`,
then the restriction of `D.negSheaf` to `C`, the structure sheaf of `D'`, and the structure
sheaf of `D` form a short exact sequence after pushforward to `X`. -/

