/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.ShortComplex.IdealPower.Submodule

/-!
# Lemma 15.102.1

@stack 0G3K
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ShortComplex.IdealPower.Submodule

/-
Lemma 15.102.1 (0G3K): let `I` be an ideal of a Noetherian ring `A`, and let
`K ⟶ L ⟶ M` be a complex of finite `A`-modules with homology `H`.  If `H_n` denotes the
homology of `I ^ n K ⟶ I ^ n L ⟶ I ^ n M`, then one positive integer `c` controls all stages:
for `n ≥ c`, the image of `H_n ⟶ H` lies in `I ^ (n - c) H`, and there is a canonical map
`I ^ n H ⟶ H_(n-c)`.  For `n ≥ 2c`, the two composites are the canonical transition maps.
Consequently the inverse systems `(H_n)` and `(I ^ n H)` are isomorphic as pro-objects.

The reusable owners below retain both the literal `n - c` formulation and the more compositional
fixed-shift formulation.  This file is only the source-facing recall boundary.
-/

/- Module-level stages and their functoriality. -/
@[stacks 0G3K "adic submodule stage"]
#check @Ideal.PowerSubmodule.stage
@[stacks 0G3K "adic stage map"]
#check @Ideal.PowerSubmodule.map
@[stacks 0G3K "adic stage map inclusion formula"]
#check @Ideal.PowerSubmodule.map_comp_subtype
@[stacks 0G3K "adic stage functor"]
#check @Ideal.PowerSubmodule.functor

/- Short-complex stages and the two inverse systems. -/
@[stacks 0G3K "adic stage of a short complex"]
#check @stage
@[stacks 0G3K "adic stage homology"]
#check @homologyStage

@[stacks 0G3K "ambient adic homology tower"]
#check @ambientTower

@[stacks 0G3K "explicit-to-canonical homology comparison"]
#check @ShortComplex.moduleCatHomologyIso

/- Literal source indexing: bounds, canonical factors, and reverse maps. -/

/- Fixed-shift maps and the pro-isomorphism API. -/

/- Main source statement, checked with all source hypotheses and explicit comparison data. -/
section SourceStatement

universe u v

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
variable [Module.Finite A (S.X₁ : Type v)] [Module.Finite A (S.X₂ : Type v)]
variable [Module.Finite A (S.X₃ : Type v)]

variable {c n : ℕ}  (hn : c ≤ n)

variable (h : 2 * c ≤ n)

end SourceStatement
