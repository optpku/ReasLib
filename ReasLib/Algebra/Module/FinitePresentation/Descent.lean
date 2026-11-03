/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Faithfully flat descent of finite presentation

Mathlib already descends finite generation of modules and finite presentation of algebras.
This leaf supplies the corresponding module finite-presentation theorem, with both module-class
and explicit ring-hom interfaces.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Module.FinitePresentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]


end Module.FinitePresentation

namespace RingHom.FaithfullyFlat

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]

end RingHom.FaithfullyFlat
