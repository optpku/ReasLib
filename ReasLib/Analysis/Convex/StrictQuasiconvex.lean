/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module
public import Mathlib.Analysis.Convex.Function
public section
open Set

/-- Strict quasiconvexity on a convex domain: interior convex combinations lie below the larger endpoint value. -/
@[expose] def StrictQuasiconvexOn (𝕜 : Type*) {E F : Type*}
    [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder F]
    (s:Set E) (f:E→F) : Prop :=
  Convex 𝕜 s ∧ ∀⦃x⦄,x∈s→∀⦃y⦄,y∈s→x≠y→∀⦃a b:𝕜⦄,
    0<a→0<b→a+b=1→f (a • x+b • y)<max (f x) (f y)

/-- A strictly quasiconvex function has at most one minimizer on its domain. -/
theorem StrictQuasiconvexOn.eq_of_isMinOn {𝕜 E F : Type*}
    [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [DenselyOrdered 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder F]
    {s:Set E} {f:E→F} {x y:E} (hf:StrictQuasiconvexOn 𝕜 s f)
    (hxMin:IsMinOn f s x) (hyMin:IsMinOn f s y) (hx:x∈s) (hy:y∈s) : x=y := by
  by_contra hxy
  obtain ⟨a,ha,ha1⟩ := exists_between (zero_lt_one : (0:𝕜)<1)
  have hb : 0<1-a := sub_pos.mpr ha1
  have hab : a+(1-a)=1 := add_sub_cancel _ _
  have hz : a • x+(1-a) • y∈s := hf.1 hx hy ha.le hb.le hab
  have heq : f x=f y := le_antisymm (hxMin hy) (hyMin hx)
  have hstrict := hf.2 hx hy hxy ha hb hab
  rw [heq,max_self] at hstrict
  exact (not_lt_of_ge (hyMin hz)) hstrict
