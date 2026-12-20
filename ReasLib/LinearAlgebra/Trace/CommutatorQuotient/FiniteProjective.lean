/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.RingTheory.Finiteness.Projective
public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient

/-!
# Finite-projective traces into the commutator quotient

The trace of a finite projective left module takes values in the additive
commutator quotient and agrees with the free trace for every splitting.
-/

@[expose] public section

noncomputable section

universe u v w

open Ring
open scoped Ring

namespace LinearMap.FiniteProjective

variable {R : Type u} [Ring R]

/-- The trace of an endomorphism of a finite projective left module, as an additive
map into the commutator quotient `R♮`. -/
noncomputable def traceNatural {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    Module.End R M →+ R♮ :=
  let h := Module.Finite.exists_comp_eq_id_of_projective R M
  let pi := h.choose_spec.choose
  let iota := h.choose_spec.choose_spec.choose
  _root_.LinearMap.traceNatural.comp
    ((LinearMap.lcomp ℤ (Fin h.choose → R) pi).toAddMonoidHom.comp
      (LinearMap.compRight ℤ iota).toAddMonoidHom)

end LinearMap.FiniteProjective
