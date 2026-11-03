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

/- Theorem 64.31.8. Let `k` be a finite field and let `X` be a geometrically irreducible
smooth projective curve over `k`. Then de Jong's conjecture holds for `n ≤ 2`: every
continuous `ρ : etaleFundamentalGroup X.left (arithmeticPoint X xbar) →ₜ*
GL (Fin n) (PowerSeries (ZMod ℓ))` has finite geometric monodromy. -/

/- Apply-form of the `n ≤ 2` case: a continuous `GL (Fin n)` power series representation
has finite geometric monodromy. -/

end AlgebraicGeometry.SchemeOverField
