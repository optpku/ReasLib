/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.EReal
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.FiniteDimensional

/-!
# Limiting subgradients of extended-real functions in the dual

At a finite base value, the norm-sequential and weak-star-sequential
constructions use Fréchet subgradients along points whose objective
values converge to the base value. Both subdifferentials are empty
at infinite base values and coincide in finite dimensions.

Adding a real-valued perturbation translates the subdifferential by its
Fréchet derivative when the derivative field is continuous at the base
point in the corresponding dual topology.
-/

@[expose] public section

section
open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Norm-sequential, value-attentive limiting subgradients at a finite base value. -/
def strongLimitingSubdifferential (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∃ r : ℝ, f x = (r : EReal) ∧
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 (r : EReal)) ∧
      ∃ q : ℕ → StrongDual ℝ E, Tendsto q atTop (𝓝 p) ∧
        ∀ n, q n ∈ frechetSubdifferential f (u n)}

/- Weak-star-sequential limiting subgradients, with the same finite base convention.
No identification with arbitrary weak-star closure is asserted. -/
def weakStarLimitingSubdifferential (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∃ r : ℝ, f x = (r : EReal) ∧
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧
      Tendsto (fun n => f (u n)) atTop (𝓝 (r : EReal)) ∧
      ∃ q : ℕ → StrongDual ℝ E,
        Tendsto (fun n => StrongDual.toWeakDual (q n)) atTop
          (𝓝 (StrongDual.toWeakDual p)) ∧
        ∀ n, q n ∈ frechetSubdifferential f (u n)}

theorem frechetSubdifferential_subset_strongLimitingSubdifferential (f : E → EReal) (x : E) :
    frechetSubdifferential f x ⊆ strongLimitingSubdifferential f x := by
  rintro p ⟨r,hr,hp⟩
  exact ⟨r,hr,fun _ => x,tendsto_const_nhds,hr ▸ tendsto_const_nhds,
    fun _ => p,tendsto_const_nhds,fun _ => ⟨r,hr,hp⟩⟩

theorem strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential
    (f : E → EReal) (x : E) :
    strongLimitingSubdifferential f x ⊆ weakStarLimitingSubdifferential f x := by
  rintro p ⟨r,hr,u,hu,hfu,q,hq,hm⟩
  exact ⟨r,hr,u,hu,hfu,q,
    NormedSpace.Dual.toWeakDual_continuous.continuousAt.tendsto.comp hq,hm⟩

theorem strongLimitingSubdifferential_coe (f : E → ℝ) (x : E) :
    strongLimitingSubdifferential (fun y => (f y : EReal)) x =
      strongLimitingSubdifferentialAt f x := by
  ext p
  constructor
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have he : r = f x := (EReal.coe_injective hr).symm
    subst r
    exact ⟨u,hu,EReal.tendsto_coe.mp hfu,q,hq,
      fun n => by simpa only [frechetSubdifferential_coe] using hm n⟩
  · rintro ⟨u,hu,hfu,q,hq,hm⟩
    exact ⟨f x,rfl,u,hu,EReal.tendsto_coe.mpr hfu,q,hq,
      fun n => by simpa only [frechetSubdifferential_coe] using hm n⟩

theorem weakStarLimitingSubdifferential_coe (f : E → ℝ) (x : E) :
    weakStarLimitingSubdifferential (fun y => (f y : EReal)) x =
      weakStarLimitingSubdifferentialAt f x := by
  ext p
  constructor
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have he : r = f x := (EReal.coe_injective hr).symm
    subst r
    exact ⟨u,hu,EReal.tendsto_coe.mp hfu,q,hq,
      fun n => by simpa only [frechetSubdifferential_coe] using hm n⟩
  · rintro ⟨u,hu,hfu,q,hq,hm⟩
    exact ⟨f x,rfl,u,hu,EReal.tendsto_coe.mpr hfu,q,hq,
      fun n => by simpa only [frechetSubdifferential_coe] using hm n⟩

theorem strongLimitingSubdifferential_eq_empty_of_eq_bot {f : E → EReal} {x : E}
    (hx : f x = ⊥) : strongLimitingSubdifferential f x = ∅ := by
  ext p; simp [strongLimitingSubdifferential,hx]

theorem strongLimitingSubdifferential_eq_empty_of_eq_top {f : E → EReal} {x : E}
    (hx : f x = ⊤) : strongLimitingSubdifferential f x = ∅ := by
  ext p; simp [strongLimitingSubdifferential,hx]

theorem weakStarLimitingSubdifferential_eq_empty_of_eq_bot {f : E → EReal} {x : E}
    (hx : f x = ⊥) : weakStarLimitingSubdifferential f x = ∅ := by
  ext p; simp [weakStarLimitingSubdifferential,hx]

theorem weakStarLimitingSubdifferential_eq_empty_of_eq_top {f : E → EReal} {x : E}
    (hx : f x = ⊤) : weakStarLimitingSubdifferential f x = ∅ := by
  ext p; simp [weakStarLimitingSubdifferential,hx]

theorem strongLimitingSubdifferential_eq_weakStarLimitingSubdifferential_of_finiteDimensional
    [FiniteDimensional ℝ E] (f : E → EReal) (x : E) :
    strongLimitingSubdifferential f x = weakStarLimitingSubdifferential f x := by
  apply Subset.antisymm (strongLimitingSubdifferential_subset_weakStarLimitingSubdifferential f x)
  rintro p ⟨r,hr,u,hu,hfu,q,hq,hm⟩
  letI : FiniteDimensional ℝ (WeakDual ℝ E) :=
    FiniteDimensional.of_injective WeakDual.toStrongDual.toLinearMap
      WeakDual.toStrongDual.injective
  have hc : Continuous (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) :=
    ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap).continuous_of_finiteDimensional
  exact ⟨r,hr,u,hu,hfu,q,hc.continuousAt.tendsto.comp hq,hm⟩

/- A locally provided derivative field continuous in the norm topology
translates the value-attentive norm-sequential limiting subdifferential.
The objective may take infinite values away from the finite witness base. -/
theorem mem_strongLimitingSubdifferential_add_real_iff
    {F : E → EReal} {g : E → ℝ} {D : E → StrongDual ℝ E}
    {x : E} {p : StrongDual ℝ E}
    (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y) (hD : ContinuousAt D x) :
    p ∈ strongLimitingSubdifferential (fun y => F y+(g y:EReal)) x ↔
      p-D x ∈ strongLimitingSubdifferential F x := by
  have hgc : ContinuousAt g x := hg.self_of_nhds.continuousAt
  constructor
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have hx : F x=((r-g x:ℝ):EReal) := by
      have hh := congrArg (fun a : EReal => a+((-g x:ℝ):EReal)) hr
      simpa only [add_assoc,←EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero,
        sub_eq_add_neg] using hh
    have hneg := EReal.tendsto_coe.mpr ((hgc.tendsto.comp hu).neg)
    have hv : Tendsto (fun n => F (u n)) atTop (𝓝 ((r-g x:ℝ):EReal)) := by
      have hh := (EReal.continuousAt_add_coe_coe r (-g x)).tendsto.comp
        (hfu.prodMk_nhds hneg)
      simpa only [Function.comp_def,add_assoc,←EReal.coe_add,add_neg_cancel,
        EReal.coe_zero,add_zero,sub_eq_add_neg] using hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hg)
    refine ⟨r-g x,hx,fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),
      hv.comp (tendsto_add_atTop_nat N),fun n => q (n+N)-D (u (n+N)),
      (hq.sub (hD.tendsto.comp hu)).comp (tendsto_add_atTop_nat N),?_⟩
    intro n
    exact (hN (n+N) (Nat.le_add_left N n)).mem_frechetSubdifferential_add_real_iff.mp (hm (n+N))
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have hx : F x+(g x:EReal)=((r+g x:ℝ):EReal) := by rw [hr,EReal.coe_add]
    have hv : Tendsto (fun n => F (u n)+(g (u n):EReal)) atTop
        (𝓝 ((r+g x:ℝ):EReal)) := by
      have hh := (EReal.continuousAt_add_coe_coe r (g x)).tendsto.comp
        (hfu.prodMk_nhds (EReal.tendsto_coe.mpr (hgc.tendsto.comp hu)))
      simpa only [Function.comp_def,EReal.coe_add] using hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hg)
    have hqd : Tendsto (fun n => q n+D (u n)) atTop (𝓝 p) := by
      simpa only [sub_add_cancel] using! hq.add (hD.tendsto.comp hu)
    refine ⟨r+g x,hx,fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),
      hv.comp (tendsto_add_atTop_nat N),fun n => q (n+N)+D (u (n+N)),
      hqd.comp (tendsto_add_atTop_nat N),?_⟩
    intro n
    apply (hN (n+N) (Nat.le_add_left N n)).mem_frechetSubdifferential_add_real_iff.mpr
    simpa only [add_sub_cancel_right] using hm (n+N)

/- The sequential weak-star version needs only weak-star continuity of the
provided derivative field. No norm continuity, completeness or finite dimension
is imposed; the same primal sequence retains its matching objective values. -/
theorem mem_weakStarLimitingSubdifferential_add_real_iff
    {F : E → EReal} {g : E → ℝ} {D : E → StrongDual ℝ E}
    {x : E} {p : StrongDual ℝ E}
    (hg : ∀ᶠ y in 𝓝 x, HasFDerivAt g (D y) y)
    (hD : ContinuousAt (fun y => StrongDual.toWeakDual (D y)) x) :
    p ∈ weakStarLimitingSubdifferential (fun y => F y+(g y:EReal)) x ↔
      p-D x ∈ weakStarLimitingSubdifferential F x := by
  have hgc : ContinuousAt g x := hg.self_of_nhds.continuousAt
  constructor
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have hx : F x=((r-g x:ℝ):EReal) := by
      have hh := congrArg (fun a : EReal => a+((-g x:ℝ):EReal)) hr
      simpa only [add_assoc,←EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero,
        sub_eq_add_neg] using hh
    have hv : Tendsto (fun n => F (u n)) atTop (𝓝 ((r-g x:ℝ):EReal)) := by
      have hh := (EReal.continuousAt_add_coe_coe r (-g x)).tendsto.comp
        (hfu.prodMk_nhds (EReal.tendsto_coe.mpr ((hgc.tendsto.comp hu).neg)))
      simpa only [Function.comp_def,add_assoc,←EReal.coe_add,add_neg_cancel,
        EReal.coe_zero,add_zero,sub_eq_add_neg] using hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hg)
    have hqd : Tendsto (fun n => StrongDual.toWeakDual (q n-D (u n))) atTop
        (𝓝 (StrongDual.toWeakDual (p-D x))) := by
      simpa only [map_sub] using! hq.sub (hD.tendsto.comp hu)
    refine ⟨r-g x,hx,fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),
      hv.comp (tendsto_add_atTop_nat N),fun n => q (n+N)-D (u (n+N)),
      hqd.comp (tendsto_add_atTop_nat N),?_⟩
    intro n
    exact (hN (n+N) (Nat.le_add_left N n)).mem_frechetSubdifferential_add_real_iff.mp (hm (n+N))
  · rintro ⟨r,hr,u,hu,hfu,q,hq,hm⟩
    have hx : F x+(g x:EReal)=((r+g x:ℝ):EReal) := by rw [hr,EReal.coe_add]
    have hv : Tendsto (fun n => F (u n)+(g (u n):EReal)) atTop
        (𝓝 ((r+g x:ℝ):EReal)) := by
      have hh := (EReal.continuousAt_add_coe_coe r (g x)).tendsto.comp
        (hfu.prodMk_nhds (EReal.tendsto_coe.mpr (hgc.tendsto.comp hu)))
      simpa only [Function.comp_def,EReal.coe_add] using hh
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually hg)
    have hqd : Tendsto (fun n => StrongDual.toWeakDual (q n+D (u n))) atTop
        (𝓝 (StrongDual.toWeakDual p)) := by
      simpa only [map_add,map_sub,sub_add_cancel] using! hq.add (hD.tendsto.comp hu)
    refine ⟨r+g x,hx,fun n => u (n+N),hu.comp (tendsto_add_atTop_nat N),
      hv.comp (tendsto_add_atTop_nat N),fun n => q (n+N)+D (u (n+N)),
      hqd.comp (tendsto_add_atTop_nat N),?_⟩
    intro n
    apply (hN (n+N) (Nat.le_add_left N n)).mem_frechetSubdifferential_add_real_iff.mpr
    simpa only [add_sub_cancel_right] using hm (n+N)
