/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module fibers at closed points

For a closed point `x` of `Spec(R)`, this leaf owns the quotient presentation
`M(x) = M / xM`, its residue-field vector-space structure, and the comparison with the canonical
tensor fiber `κ(x) ⊗[R] M`.

@stack 0GV8
-/

@[expose] public section

open scoped TensorProduct

universe u v

set_option quotPrecheck false in
scoped[ClosedPointFiber] notation:max "κ(" x:max ")" =>
  Ideal.ResidueField ((x).1.asIdeal)

namespace Module

variable {R : Type u} [CommRing R]

/-- Situation 15.128.1 (1), tag 0GV8: the fiber of an `R`-module `N` at a closed point `x` is
the quotient `N / xN`. -/
@[stacks 0GV8 "closed-point module fiber"]
abbrev ClosedPointFiber (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) : Type v :=
  N ⧸ x.1.asIdeal • (⊤ : Submodule R N)

end Module

scoped[ClosedPointFiber] notation:max N:max "﹙" x:max "﹚" =>
  Module.ClosedPointFiber N x

namespace Module.ClosedFiber

variable {R : Type u} [CommRing R]

open scoped ClosedPointFiber

-- Proof strategy: apply `PrimeSpectrum.isClosed_singleton_iff_isMaximal` to the closed-singleton
-- witness carried by `x : closedPoints (PrimeSpectrum R)`.

-- Proof strategy: expose the standard `R / x` quotient action, transport it through
-- `residueFieldAlgEquiv`, and apply `IsScalarTower.of_algebraMap_smul`; compatibility follows from
-- the algebra equivalence's `commutes` lemma.

-- Proof strategy: use finiteness of scalar extension to make `κ(x) ⊗[R] N` finite-dimensional,
-- then transport the instance across `tensorEquiv N x`.

-- Proof strategy: obtain `Module.Finite R N` from finite presentation and apply
-- `finiteDimensional_of_finite N x`.

/-- Situation 15.128.1 (3), tag 0GV8: the image `s(x)` of `s : N` in the closed-point fiber. -/
@[stacks 0GV8 "section image in a closed-point fiber"]
abbrev mk {N : Type v} [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (s : N) : N﹙x﹚ :=
  Submodule.Quotient.mk s

scoped[ClosedPointFiber] notation:max s:max "⟮" x:max "⟯" =>
  Module.ClosedFiber.mk x s

end Module.ClosedFiber
