/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.CrossRefAttribute

/-!
# Duals of cokernels of injective finite-free endomorphisms

An injective endomorphism of a finite free module has cokernel with zero linear dual.  The
annihilator statement is the reusable core, while the final theorem records the standard
`Fin n → R` presentation from the source.

@stack 0EWY
-/

@[expose] public section

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

-- Proof strategy: choose a finite basis of the free module and use the determinant/adjugate
-- description of the dual endomorphism to show that every functional vanishing on `range phi`
-- is zero; conclude the submodule equality by extensionality.

-- Proof strategy: precompose a quotient functional with `Submodule.mkQ`; its kernel contains
-- `range phi`, so it lies in `range phi`'s dual annihilator.  Apply
-- `range_dualAnnihilator_eq_bot_of_injective` and quotient induction to show the original
-- functional is zero, then use `subsingleton_iff`.

-- Proof strategy: obtain
-- `quotient_range_dual_subsingleton_of_injective phi hphi` and eliminate `f` against the zero
-- functional using the resulting subsingleton equality.

-- Proof strategy: specialize `quotient_range_dual_eq_zero_of_injective` to the canonical finite
-- free module `Fin n → R`; its standard `Module.Free` and `Module.Finite` instances discharge the
-- structural hypotheses.

end LinearMap
