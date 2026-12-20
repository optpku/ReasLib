/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Invariant.Profinite
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Galois Actions After Separable Closure

This leaf specializes the neutral left tensor-factor action to a separable
closure.  The action itself is canonical and globally available.  The right
scalar structure and discrete topology are intentionally scoped: they are the
choices needed by the profinite invariant-extension theorem, but are not the
only structures a tensor product may reasonably carry.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra.TensorProduct.SeparableClosure.Galois

open scoped Algebra.TensorProduct.Right

variable {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K]

namespace Action

end Action

/- Re-export the neutral right tensor-factor algebra through the separable-closure scope, so the
specialized continuous-action support is enabled by one scoped import. -/
attribute [scoped instance]
  Algebra.TensorProduct.rightAlgebra

/-- The discrete topology used on `SeparableClosure k ⊗[k] K` by the profinite
invariant-extension argument.  Enable it with
`open scoped Algebra.TensorProduct.SeparableClosure.Galois`. -/
noncomputable scoped instance topology :
    TopologicalSpace (SeparableClosure k ⊗[k] K) :=
  ⊥

end Algebra.TensorProduct.SeparableClosure.Galois

section

open scoped Algebra.TensorProduct.SeparableClosure.Galois

variable {k : Type u} {K : Type v}
variable [Field k] [Field K] [Algebra k K]

#guard_msgs(drop info) in
#synth Algebra K (SeparableClosure k ⊗[k] K)

end
