/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite generation and operations on finite families

This module re-exports the definitions of finitely generated submodules and ideals,
finite modules, and finite ring and algebra homomorphisms. A ring homomorphism is
finite when its target is finitely generated as a module over its source.
The module also re-exports formulas for sums and products indexed by `Fin n`,
including formulas that split off the first or last term.
-/

@[expose] public section

open scoped BigOperators

universe u v

namespace RingHom

end RingHom
