/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

@[expose] public section

/-!
# Base change of residue-field fibers

@stack 0BRB
@stack 00FI

This leaf owns the canonical algebra equivalence between a residue-field fiber
after tensor-product base change and the corresponding scalar extension of the
original fiber.
-/

noncomputable section

open scoped TensorProduct

universe u v w

namespace Ideal.Fiber

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- If the residue-field map at a base-change point is bijective, its fiber after
base change is canonically ring-equivalent to the original fiber. -/
@[stacks 0BRB "fiber base change with bijective residue fields"]
noncomputable def baseChangeRingEquiv
    {R' : Type w} [CommRing R'] [Algebra R R']
    (p : Ideal R) [p.IsPrime] (q : Ideal R') [q.IsPrime] [q.LiesOver p]
    (hκ : Function.Bijective
      (Ideal.ResidueField.map p q (algebraMap R R') (q.over_def p))) :
    q.Fiber (R' ⊗[R] S) ≃+* p.Fiber S :=
  -- Local declaration justification (instance diamond): Mathlib deliberately keeps the
  -- localized lying-over algebra explicit because registering it globally creates competing paths.
  let _ : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  let e : q.Fiber (R' ⊗[R] S) ≃ₐ[p.ResidueField] p.Fiber S :=
    ((Algebra.TensorProduct.cancelBaseChange
      R R' q.ResidueField q.ResidueField S).restrictScalars _).trans
      (Algebra.TensorProduct.congr
        (.symm <| .ofBijective (Algebra.ofId _ _) hκ)
        (AlgEquiv.refl : S ≃ₐ[R] S))
  e.toRingEquiv

end Ideal.Fiber
