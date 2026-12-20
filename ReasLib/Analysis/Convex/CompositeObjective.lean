/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.BlockUpdate
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Data.EReal.FiniteSum

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

/-! Effective-domain facts for a real-valued term plus a finite separable EReal term. -/

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}

/-- Adding a finite real-valued term to a separable extended-real sum preserves its effective domain. -/
theorem effective_domain_toEReal_composite_iff_separableSum
    (f : (∀ i, E i) → ℝ) (g : (∀ i, E i → EReal))
    {z : (∀ i, E i)} :
    z ∈ effective_domain (fun x ↦ f x + separableSum g x) ↔
      z ∈ effective_domain (separableSum g) := by
  have hf_ne_bot : Function.toEReal f z ≠ ⊥ := by simp [Function.toEReal]
  have hf_ne_top : Function.toEReal f z ≠ ⊤ := by simp [Function.toEReal]
  simpa [effective_domain, Function.toEReal, lt_top_iff_ne_top] using
    (EReal.add_ne_top_iff_ne_top_right (x := Function.toEReal f z)
      (y := separableSum g z) hf_ne_bot hf_ne_top)

/-- A real-valued term plus a finite sum of proper block penalties never equals `-∞`. -/
theorem toEReal_composite_ne_bot_of_separableSum_proper
    (f : (∀ i, E i) → ℝ) (g : (∀ i, E i → EReal))
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (z : (∀ i, E i)) :
    (Function.toEReal f z + separableSum g z) ≠ ⊥ := by
  have hseparable_ne_bot : separableSum g z ≠ ⊥ := by
    simpa [separableSum_apply] using
      finset_sum_ne_bot_of_forall_neBot
        (fun i (_ : Unit) ↦ g i (z i)) Finset.univ
        (fun i _ _ ↦ (hg_proper i).ne_bot (z i)) ()
  rw [EReal.add_ne_bot_iff]
  exact ⟨by simp [Function.toEReal], hseparable_ne_bot⟩

/-- Finiteness of a real term plus a proper separable sum forces each block value to be finite. -/
theorem block_mem_effective_domain_of_mem_toEReal_composite
    (f : (∀ i, E i) → ℝ) (g : (∀ i, E i → EReal))
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (∀ i, E i)}
    (hx : x ∈ effective_domain (fun y ↦ f y + separableSum g y)) (i : ι) :
    x i ∈ effective_domain (g i) := by
  have hx_separable : x ∈ effective_domain (separableSum g) :=
    (effective_domain_toEReal_composite_iff_separableSum f g).mp hx
  exact block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hx_separable i

/-- Replacing one block by a point in its effective domain preserves composite feasibility. -/
theorem update_mem_effective_domain_of_block_mem_toEReal_composite
    [DecidableEq ι]
    (f : (∀ i, E i) → ℝ) (g : (∀ i, E i → EReal))
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (∀ i, E i)} (i : ι) {yi : E i}
    (hx : x ∈ effective_domain (fun y ↦ f y + separableSum g y))
    (hyi : yi ∈ effective_domain (g i)) :
    Function.update x i yi ∈
      effective_domain (fun y ↦ f y + separableSum g y) := by
  classical
  let y : (∀ j, E j) := Function.update x i yi
  have hy_block : ∀ j, y j ∈ effective_domain (g j) := by
    intro j
    by_cases hji : j = i
    · subst hji; simpa [y]
    · simpa [y, Function.update, hji] using
        block_mem_effective_domain_of_mem_toEReal_composite f g hg_proper hx j
  have hy_separable : y ∈ effective_domain (separableSum g) := by
    have hfinite : ∀ j, g j (y j) = (((g j (y j)).toReal : ℝ) : EReal) := by
      intro j
      exact (EReal.coe_toReal (mem_effective_domain.mp (hy_block j)).ne
        ((hg_proper j).ne_bot (y j))).symm
    have hy_sum : separableSum g y = (((∑ j, (g j (y j)).toReal : ℝ) : ℝ) : EReal) := by
      rw [separableSum_apply]
      calc
        (∑ j, g j (y j)) = ∑ j, (((g j (y j)).toReal : ℝ) : EReal) := by
          exact Finset.sum_congr rfl (fun j _ ↦ hfinite j)
        _ = (((∑ j, (g j (y j)).toReal : ℝ) : ℝ) : EReal) := by
          simpa using (ereal_coe_sum (s := Finset.univ)
            (φ := fun j ↦ (g j (y j)).toReal)).symm
    rw [mem_effective_domain, hy_sum]
    simp
  exact (effective_domain_toEReal_composite_iff_separableSum f g).2 hy_separable

section

variable [∀ i, AddCommGroup (E i)]
variable {g : (i : ι) → E i → EReal}

/-- If the block penalties are proper, replacing one block of a point in the effective
domain of their separable sum by a value in that block's effective domain preserves feasibility. -/
theorem block_coordinate_update_mem_effective_domain_separableSum
    (hg_proper : ∀ j, IsProperExtendedRealFunction (g j))
    {i : ι} {x : (j : ι) → E j}
    (hx : x ∈ effective_domain (separableSum g))
    {yi : E i} (hyi : yi ∈ effective_domain (g i)) :
    block_coordinate_update x i (yi - x i) ∈ effective_domain (separableSum g) := by
  classical
  rw [block_coordinate_update_eq_update_target, mem_effective_domain, separableSum_apply]
  refine ereal_sum_lt_top Finset.univ (fun j ↦ g j (Function.update x i yi j)) ?_
  intro j _
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self] using mem_effective_domain.mp hyi
  · rw [Function.update_of_ne hji]
    exact mem_effective_domain.mp
      (block_mem_effective_domain_of_mem_separableSum_effective_domain g hg_proper hx j)

/-- After a one-block displacement to `yi`, the composite objective is the coupling term
at the updated point plus the active penalty at `yi` and the unchanged inactive penalties. -/
theorem block_update_full_objective_split
    [DecidableEq ι] {f : ((j : ι) → E j) → EReal}
    {i : ι} {x : (j : ι) → E j} (yi : E i) :
    (f + separableSum g) (block_coordinate_update x i (yi - x i)) =
      f (block_coordinate_update x i (yi - x i)) + g i yi +
        ∑ j ∈ Finset.univ.erase i, g j (x j) := by
  rw [Pi.add_apply, separableSum_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), block_coordinate_update_apply_target,
    add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j hj ↦
    congrArg (g j) (block_coordinate_update_apply_ne x (yi - x i) (Finset.ne_of_mem_erase hj))

end
