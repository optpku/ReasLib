/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import ReasLib.Algebra.BigOperators.MultisetProducts.Weighted
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Real-parameter products of complex affine factors

The product of the factors `1 - a t v` over a multiset is continuous in the real
parameter `t`. Its derivative is a weighted sum of products omitting one occurrence.
-/

public section

namespace Complex

/-- The complex product `∏ⱼ (1 - a t qⱼ)` with real scale `a` and parameter `t`. -/
@[expose] noncomputable def affineProd (a : ℝ) (q : Multiset ℂ) (t : ℝ) : ℂ :=
  (q.map (fun v => 1 - (a : ℂ) * (t : ℂ) * v)).prod

/-- Every factor is one at parameter zero, so the affine product is one. -/
@[simp] lemma affineProd_zero (a : ℝ) (q : Multiset ℂ) : affineProd a q 0 = 1 := by
  simp [affineProd]

/-- `F'(t) = -a ∑ⱼ qⱼ ∏_{k≠j}(1 - a t q_k)`. -/
lemma hasDerivAt_affineProd (a t : ℝ) : ∀ (q : Multiset ℂ),
    HasDerivAt (affineProd a q)
      (-(a : ℂ) * Multiset.sumEraseProdWeighted q id (fun v => 1 - (a : ℂ) * (t : ℂ) * v)) t := by
  intro q
  induction q using Multiset.induction_on with
  | empty =>
    have he : affineProd a 0 = fun _ : ℝ => (1 : ℂ) := by funext s; simp [affineProd]
    rw [he, Multiset.sumEraseProdWeighted_zero, mul_zero]
    exact hasDerivAt_const t 1
  | cons v r ih =>
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => 1 - (a : ℂ) * (s : ℂ) * v) (-((a : ℂ) * v)) t := by
      simpa using ((h0.const_mul (a : ℂ)).mul_const v).const_sub 1
    have h2 := h1.mul ih
    have hfun : affineProd a (v ::ₘ r)
        = fun s : ℝ => (1 - (a : ℂ) * (s : ℂ) * v) * affineProd a r s := by
      funext s
      simp only [affineProd, Multiset.map_cons, Multiset.prod_cons]
    have hderiv : -(a : ℂ) * (v * (r.map (fun w => 1 - (a : ℂ) * (t : ℂ) * w)).prod
          + (1 - (a : ℂ) * (t : ℂ) * v) *
              Multiset.sumEraseProdWeighted r id (fun w => 1 - (a : ℂ) * (t : ℂ) * w))
        = -((a : ℂ) * v) * affineProd a r t
          + (1 - (a : ℂ) * (t : ℂ) * v)
              * (-(a : ℂ) * Multiset.sumEraseProdWeighted r id (fun w => 1 - (a : ℂ) * (t : ℂ) * w)) := by
      simp only [affineProd]
      ring
    rw [hfun, Multiset.sumEraseProdWeighted_cons, id_eq, hderiv]
    exact h2

/-- The product of the affine factors is continuous in the real parameter. -/
lemma continuous_affineProd (a : ℝ) (q : Multiset ℂ) : Continuous (affineProd a q) := by
  unfold affineProd
  exact continuous_multiset_prod q (fun v _ => by fun_prop)

end Complex
