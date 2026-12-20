/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Polynomial-time maps

A `PolynomialTimeMap` packages a function with a specified runtime and
natural-coefficient polynomial bounds on that runtime and the output encoding
size, both in terms of the input encoding size.

Under composition, the recorded runtimes add. Substituting the first map's
output-size bound into the second map's time and output-size bounds yields
polynomial bounds in the original input size.
-/

@[expose] public section

/-- A polynomial-time map records an explicit function, a running-time function with a polynomial
bound in the input encoding size, and a polynomial bound for the encoding size of its output. -/
structure PolynomialTimeMap
    (α : Type)
    (β : Type)
    (inputEncodingSize : α → ℕ)
    (outputEncodingSize : β → ℕ) where
  toFun : α → β
  runtime : α → ℕ
  timeBound : Polynomial ℕ
  runtime_le : ∀ a : α, runtime a ≤ timeBound.eval (inputEncodingSize a)
  outputSizeBound : Polynomial ℕ
  outputSize_le : ∀ a : α, outputEncodingSize (toFun a) ≤ outputSizeBound.eval (inputEncodingSize a)

namespace PolynomialTimeMap

private lemma polynomialEvalNatMonotone (p : Polynomial ℕ) :
    Monotone p.eval := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro q r hq hr x y hxy
    simpa [Polynomial.eval_add] using add_le_add (hq hxy) (hr hxy)
  · intro n a x y hxy
    simpa [Polynomial.eval_monomial, Nat.mul_comm] using
      mul_le_mul_left (pow_le_pow_left' hxy n) a

/-- The runtime bound for composition of polynomial-time maps. -/
theorem compRuntimeLe
    {α β γ : Type}
    {inputEncodingSize : α → ℕ}
    {middleEncodingSize : β → ℕ}
    {outputEncodingSize : γ → ℕ}
    (f : PolynomialTimeMap β γ middleEncodingSize outputEncodingSize)
    (g : PolynomialTimeMap α β inputEncodingSize middleEncodingSize) :
    ∀ a : α,
      g.runtime a + f.runtime (g.toFun a) ≤
        (g.timeBound + f.timeBound.comp g.outputSizeBound).eval (inputEncodingSize a) := by
  intro a
  have hgRuntime := g.runtime_le a
  have hfRuntime := f.runtime_le (g.toFun a)
  have hgOutput := g.outputSize_le a
  have hfTimeMonotone :
      f.timeBound.eval (middleEncodingSize (g.toFun a)) ≤
        f.timeBound.eval (g.outputSizeBound.eval (inputEncodingSize a)) :=
    polynomialEvalNatMonotone f.timeBound hgOutput
  calc
    g.runtime a + f.runtime (g.toFun a) ≤
        g.timeBound.eval (inputEncodingSize a) +
          f.timeBound.eval (middleEncodingSize (g.toFun a)) := by
      exact add_le_add hgRuntime hfRuntime
    _ ≤ g.timeBound.eval (inputEncodingSize a) +
        f.timeBound.eval (g.outputSizeBound.eval (inputEncodingSize a)) := by
      simpa using
        add_le_add_left hfTimeMonotone (g.timeBound.eval (inputEncodingSize a))
    _ = (g.timeBound + f.timeBound.comp g.outputSizeBound).eval (inputEncodingSize a) := by
      rw [Polynomial.eval_add, Polynomial.eval_comp]

/-- The output-size bound for composition of polynomial-time maps. -/
theorem compOutputSizeLe
    {α β γ : Type}
    {inputEncodingSize : α → ℕ}
    {middleEncodingSize : β → ℕ}
    {outputEncodingSize : γ → ℕ}
    (f : PolynomialTimeMap β γ middleEncodingSize outputEncodingSize)
    (g : PolynomialTimeMap α β inputEncodingSize middleEncodingSize) :
    ∀ a : α,
      outputEncodingSize (f.toFun (g.toFun a)) ≤
        (f.outputSizeBound.comp g.outputSizeBound).eval (inputEncodingSize a) := by
  intro a
  have hfOutput := f.outputSize_le (g.toFun a)
  have hgOutput := g.outputSize_le a
  have hfOutputMonotone :
      f.outputSizeBound.eval (middleEncodingSize (g.toFun a)) ≤
        f.outputSizeBound.eval (g.outputSizeBound.eval (inputEncodingSize a)) :=
    polynomialEvalNatMonotone f.outputSizeBound hgOutput
  calc
    outputEncodingSize (f.toFun (g.toFun a)) ≤
        f.outputSizeBound.eval (middleEncodingSize (g.toFun a)) := by
      exact hfOutput
    _ ≤ f.outputSizeBound.eval (g.outputSizeBound.eval (inputEncodingSize a)) := by
      exact hfOutputMonotone
    _ = (f.outputSizeBound.comp g.outputSizeBound).eval (inputEncodingSize a) := by
      rw [Polynomial.eval_comp]

/-- Compose two polynomial-time maps, with composed runtime and output-size bounds. -/
noncomputable def comp
    {α β γ : Type}
    {inputEncodingSize : α → ℕ}
    {middleEncodingSize : β → ℕ}
    {outputEncodingSize : γ → ℕ}
    (f : PolynomialTimeMap β γ middleEncodingSize outputEncodingSize)
    (g : PolynomialTimeMap α β inputEncodingSize middleEncodingSize) :
    PolynomialTimeMap α γ inputEncodingSize outputEncodingSize where
  toFun := fun a ↦ f.toFun (g.toFun a)
  runtime := fun a ↦ g.runtime a + f.runtime (g.toFun a)
  timeBound := g.timeBound + f.timeBound.comp g.outputSizeBound
  runtime_le := compRuntimeLe f g
  outputSizeBound := f.outputSizeBound.comp g.outputSizeBound
  outputSize_le := compOutputSizeLe f g

/-- Evaluating the composed polynomial-time map agrees with ordinary function composition. -/
theorem comp_apply
    {α β γ : Type}
    {inputEncodingSize : α → ℕ}
    {middleEncodingSize : β → ℕ}
    {outputEncodingSize : γ → ℕ}
    (f : PolynomialTimeMap β γ middleEncodingSize outputEncodingSize)
    (g : PolynomialTimeMap α β inputEncodingSize middleEncodingSize)
    (a : α) :
    (comp f g).toFun a = f.toFun (g.toFun a) := by
  simp [comp]

end PolynomialTimeMap
