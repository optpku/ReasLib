/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal

/-!
# Faithful flatness detected by residue-field fibers

This leaf places the fiberwise criteria on `Module.FaithfullyFlat`, while the
maximal-ideal tensor/quotient comparison remains owned by
`Ideal.ResidueField`.

@stack 00HP
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Module.FaithfullyFlat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.FaithfullyFlat
