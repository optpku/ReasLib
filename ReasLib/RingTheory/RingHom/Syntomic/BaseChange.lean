/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import ReasLib.RingTheory.RingHom.Syntomic.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Base Change of Syntomic Ring Homomorphisms

This leaf owns stability of the intrinsic `RingHom.Syntomic` predicate under
the canonical tensor-product base change of commutative algebras.
-/

open scoped TensorProduct

universe u v w

namespace RingHom

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']

namespace HasLocalCompleteIntersectionFibers

end HasLocalCompleteIntersectionFibers

namespace Syntomic

end Syntomic

end RingHom
