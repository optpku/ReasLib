/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Int.Interval
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient.FiniteProjective

/-!
# Alternating traces of bounded finite-projective cochain complexes

The signed sum of termwise traces is independent of the bounding interval
and is invariant under homotopy and homotopy retractions.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory HomologicalComplex
open scoped Ring

namespace CochainComplex.IsBoundedFiniteProjective

variable {R : Type u} [Ring R]
variable {P : CochainComplex (ModuleCat R) ℤ} [hP : P.IsBoundedFiniteProjective]

/-- The alternating trace of an endomorphism of a bounded finite-projective
cochain complex, as an additive map into `R♮`. -/
noncomputable def traceNatural : (P ⟶ P) →+ R♮ :=
  let h := hP.bounded
  let a := h.choose
  let b := h.choose_spec.choose
  ∑ i ∈ Finset.Icc a b,
    Int.negOnePow i •
      (LinearMap.FiniteProjective.traceNatural.comp
        (ModuleCat.homAddEquiv.toAddMonoidHom.comp (Hom.fAddMonoidHom i)))

end CochainComplex.IsBoundedFiniteProjective
