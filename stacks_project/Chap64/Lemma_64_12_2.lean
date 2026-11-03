/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Noetherian
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

/- Lemma 64.12.2. Let `R` be a left Noetherian ring and `K` an object of
`D(R)`. Then `K` is perfect if and only if it has finite Tor-dimension and,
for every `i : ℤ`, the cohomology module `H^i(K)` is a finite left `R`-module.

Stacks states the lemma for a possibly noncommutative left Noetherian ring.
The Lean statement is the commutative specialization supported by
`HasFiniteTorDimension`, whose module-category API requires `[CommRing R]`.
The assumption `[IsNoetherianRing R]` records left-Noetherianity. Finite
Tor-dimension already forces `K` to lie in `Dᵇ(R)`. -/

end CategoryTheory.DerivedCategory
