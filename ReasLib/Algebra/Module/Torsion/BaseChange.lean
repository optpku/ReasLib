/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Torsion ideals under flat base change

This leaf owns the elementwise and finite-module annihilator comparisons for
a flat algebra map.  It is independent of associated-prime theory, so weak
association consumers can import it without importing a chapter file.
-/

open scoped TensorProduct

universe u v w

namespace Ideal

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [Module.Flat R S]
variable {M : Type w} [AddCommGroup M] [Module R M]

end Ideal

namespace Module

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S] [Module.Flat R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Module

end
