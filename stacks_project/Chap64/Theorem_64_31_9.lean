/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.DeJong
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.SchemeOverField
open scoped PowerSeries.WithPiTopology

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Theorem 64.31.9. Let `k` be a finite field and let `X` be a geometrically irreducible
smooth projective curve over `k`. If the prime `ℓ` differs from the characteristic of `k`
and `2 * n < ℓ`, every continuous rank-`n` power-series representation has finite geometric
monodromy. Gaitsgory's Theorem 3.5 and Lemma 3.4 combine with de Jong's Theorem 2.17 to
cover all representations. The source's qualification "modulo some unproven things"
refers to the sheaf/trace formalism and geometric Satake in Gaitsgory §§1.4 and 1.6;
these remain proof dependencies. -/

/- Apply-form of the `2 * n < ℓ` case, with `ℓ` different from the characteristic of `k`:
a continuous `GL (Fin n)` power-series representation has finite geometric monodromy. -/

end AlgebraicGeometry.SchemeOverField
