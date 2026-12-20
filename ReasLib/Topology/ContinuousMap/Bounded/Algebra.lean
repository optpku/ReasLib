/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Limits in singly generated algebras of bounded continuous functions

If a bounded continuous real-valued function converges along a filter, then
every function in the real algebra it generates also converges along that
filter. Each such function is a polynomial in the generator, and its limit
is the value of that polynomial at the generator's limit.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15,
  Section 1 (the case of the arctangent at positive infinity).
-/

open scoped BoundedContinuousFunction Topology

namespace BoundedContinuousFunction

/-- If a bounded continuous real-valued function tends to a finite limit along a filter, then
every member of the real subalgebra it generates also tends to a finite limit along that filter.
For a polynomial in the generator, the limit is that polynomial evaluated at the generator's
limit. -/
public theorem exists_tendsto_of_mem_adjoin_singleton {X : Type*} [TopologicalSpace X]
    {F : Filter X} {g f : X →ᵇ ℝ} {L : ℝ}
    (hg : Filter.Tendsto (fun x ↦ g x) F (𝓝 L))
    (hf : f ∈ Algebra.adjoin ℝ ({g} : Set (X →ᵇ ℝ))) :
    ∃ l : ℝ, Filter.Tendsto (fun x ↦ f x) F (𝓝 l) := by
  obtain ⟨p, rfl⟩ := Algebra.adjoin_mem_exists_aeval ℝ g hf
  have heval (x : X) : (Polynomial.aeval g p : X →ᵇ ℝ) x = p.eval (g x) := by
    have h := Polynomial.aeval_algHom_apply
      ((ContinuousMap.evalAlgHom ℝ ℝ x).comp (toContinuousMapₐ ℝ)) g p
    change Polynomial.aeval (g x) p = (Polynomial.aeval g p : X →ᵇ ℝ) x at h
    rw [Polynomial.coe_aeval_eq_eval] at h
    exact h.symm
  refine ⟨p.eval L, ?_⟩
  simpa only [heval, Function.comp_def] using (p.continuous.tendsto L).comp hg

end BoundedContinuousFunction
