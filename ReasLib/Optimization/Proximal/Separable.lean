/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Lean.PrivateAccess
import Mathlib.Data.EReal.BigOperators

/-!
# Proximal mappings of separable sums

On a finite dependent `L²` product, the proximal objective of a separable
sum decomposes into the sum of the coordinate proximal objectives.
Coordinate minimizers can be assembled into a product minimizer. For
proper coordinate functions, the converse identifies the entire proximal
set coordinatewise and gives the corresponding criterion for a singleton.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/-- The proximal objective of a separable sum on a finite L² product equals the sum of the coordinate proximal objectives. -/
lemma separable_proximal_objective_eq_sum_coordinate_objectives
    (f : ∀ i, E i → EReal) (x y : PiLp (2 : ENNReal) E) :
    proximal_objective (PiLp.separableSum f) x y =
      ∑ i, proximal_objective (f i) (x i) (y i) := by
  -- Expand both the separable term and the `L²` penalty into coordinatewise finite sums.
  rw [proximal_objective_apply, PiLp.separableSum_apply, PiLp.norm_sq_eq_of_L2]
  simp_rw [PiLp.sub_apply]
  have hquad :
      ((((1 / 2 : ℝ) * ∑ i, ‖y i - x i‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        ∑ i, ((((1 / 2 : ℝ) * ‖y i - x i‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
    rw [Finset.mul_sum]
    exact
      (EReal.coe_finsetSum Finset.univ
        (fun i : ι ↦ (1 / 2 : ℝ) * ‖y i - x i‖ ^ (2 : ℕ)))
  -- After distributing the quadratic penalty, each coordinate contributes independently.
  rw [hquad, ← Finset.sum_add_distrib]
  simp [proximal_objective_apply]

/-- Coordinatewise proximal memberships assemble into proximal membership for the separable
sum on a finite dependent L² product, without properness assumptions. -/
theorem mem_prox_separableSum_of_coordinatewise
    {φ : ∀ i, E i → EReal}
    {x : PiLp (2 : ENNReal) E}
    {y : ∀ i, E i}
    (hy : ∀ i, y i ∈ prox[φ i] (x i)) :
    WithLp.toLp 2 y ∈ prox[PiLp.separableSum φ] x := by
  -- Rewrite proximal membership as global minimization of the separable proximal objective.
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
  intro z
  have hyCoord :
      ∀ i, IsMinOn (proximal_objective (φ i) (x i)) Set.univ (y i) := by
    intro i
    exact (mem_proximal_mapping_iff.mp (hy i))
  have hyCoordLe :
      ∀ i u, proximal_objective (φ i) (x i) (y i) ≤ proximal_objective (φ i) (x i) u := by
    intro i u
    exact (isMinOn_univ_iff.mp (hyCoord i)) u
  -- Separate the product-space objective into the finite sum of coordinate objectives.
  rw [separable_proximal_objective_eq_sum_coordinate_objectives φ x (WithLp.toLp 2 y)]
  rw [separable_proximal_objective_eq_sum_coordinate_objectives φ x z]
  exact Finset.sum_le_sum (fun i _ ↦ by simpa using hyCoordLe i (z i))


/-- Every coordinate proximal objective is strictly below top at a global minimizer of a proper separable proximal objective. -/
lemma coordinate_objective_lt_top_of_isMinOn_separable
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E)
    (hy : IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y) (i : ι) :
    proximal_objective (f i) (x i) (y i) < ⊤ := by
  classical
  let G : ∀ i, E i → EReal := fun j u ↦ proximal_objective (f j) (x j) u
  have hG_ne_bot : ∀ j u, G j u ≠ ⊥ := by
    intro j u
    -- Properness rules out `⊥`, and the quadratic term is always finite.
    simpa [G, proximal_objective_apply, EReal.add_ne_bot_iff] using
      (show f j u ≠ ⊥ ∧ ((((1 / 2 : ℝ) * ‖u - x j‖ ^ (2 : ℕ)) : ℝ) : EReal) ≠ ⊥ from
        ⟨(hf_proper j).ne_bot u, EReal.coe_ne_bot _⟩)
  choose w hw using fun j ↦ (hf_proper j).effective_domain_nonempty
  let z : PiLp (2 : ENNReal) E := WithLp.toLp 2 w
  have hGz_top : ∀ j, G j (z j) < ⊤ := by
    intro j
    -- The properness witness gives a finite function value, and the quadratic term is finite.
    have hw_top : f j (w j) < ⊤ := by
      simpa using hw j
    simpa [G, z, proximal_objective_apply] using!
      EReal.add_lt_top (lt_top_iff_ne_top.mp hw_top) (EReal.coe_ne_top _)
  have hz_top : proximal_objective (PiLp.separableSum f) x z < ⊤ := by
    -- Summing the finite coordinate objectives keeps the comparison point finite.
    rw [separable_proximal_objective_eq_sum_coordinate_objectives]
    exact ereal_sum_lt_top Finset.univ (fun j ↦ G j (z j)) (fun j _ ↦ hGz_top j)
  have hy_univ :
      ∀ v,
        proximal_objective (PiLp.separableSum f) x y ≤
          proximal_objective (PiLp.separableSum f) x v :=
    isMinOn_univ_iff.mp hy
  have hy_top :
      proximal_objective (PiLp.separableSum f) x y < ⊤ :=
    lt_of_le_of_lt (hy_univ z) hz_top
  have hsum_y_top :
      (∑ j, G j (y j)) < ⊤ := by
    rw [← separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := y)]
    exact hy_top
  by_contra htop
  have hrest_ne_bot :
      Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j)) ≠ ⊥ :=
    finset_sum_ne_bot_of_forall_neBot (fun j (_ : Unit) ↦ G j (y j))
      (Finset.univ.erase i) (fun j _ _ ↦ hG_ne_bot j (y j)) ()
  have hsum_eq_top : (∑ j, G j (y j)) = ⊤ := by
    -- A single `⊤` coordinate forces the whole finite sum to be `⊤`.
    calc
      ∑ j, G j (y j) = G i (y i) + Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j)) := by
        symm
        exact Finset.add_sum_erase Finset.univ (fun j ↦ G j (y j)) (Finset.mem_univ i)
      _ = ⊤ := by
        rw [
          show G i (y i) = ⊤ by exact le_antisymm le_top (not_lt.mp htop),
          EReal.top_add_of_ne_bot hrest_ne_bot
        ]
  exact (lt_top_iff_ne_top.mp hsum_y_top) hsum_eq_top

/-- A point globally minimizes a proper separable proximal objective if and only if every coordinate minimizes its coordinate proximal objective. -/
lemma isMinOn_proximal_objective_separable_iff
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E) :
    IsMinOn (proximal_objective (PiLp.separableSum f) x) Set.univ y ↔
      ∀ i, IsMinOn (proximal_objective (f i) (x i)) Set.univ (y i) := by
  classical
  let G : ∀ i, E i → EReal := fun i u ↦ proximal_objective (f i) (x i) u
  have hG_ne_bot : ∀ i u, G i u ≠ ⊥ := by
    intro i u
    -- Properness rules out `⊥` at every coordinate objective.
    simpa [G, proximal_objective_apply, EReal.add_ne_bot_iff] using
      (show f i u ≠ ⊥ ∧ ((((1 / 2 : ℝ) * ‖u - x i‖ ^ (2 : ℕ)) : ℝ) : EReal) ≠ ⊥ from
        ⟨(hf_proper i).ne_bot u, EReal.coe_ne_bot _⟩)
  constructor
  · intro hy
    have hy_univ :
        ∀ z,
          proximal_objective (PiLp.separableSum f) x y ≤
            proximal_objective (PiLp.separableSum f) x z :=
      isMinOn_univ_iff.mp hy
    intro i
    rw [isMinOn_univ_iff]
    intro u
    let z : PiLp (2 : ENNReal) E := WithLp.toLp 2 (Function.update (fun j ↦ y j) i u)
    let r : EReal := Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j))
    have hr_ne_bot : r ≠ ⊥ := by
      -- The unchanged coordinates stay away from `⊥`.
      exact finset_sum_ne_bot_of_forall_neBot (fun j (_ : Unit) ↦ G j (y j))
        (Finset.univ.erase i) (fun j _ _ ↦ hG_ne_bot j (y j)) ()
    have hGy_top : ∀ j, G j (y j) < ⊤ := by
      intro j
      exact coordinate_objective_lt_top_of_isMinOn_separable f hf_proper x y hy j
    have hr_top : r < ⊤ := by
      -- The unchanged remainder is finite because every coordinate objective at `y` is finite.
      exact ereal_sum_lt_top (Finset.univ.erase i) (fun j ↦ G j (y j))
        (fun j hj ↦ hGy_top j)
    have hr_coe : ((r.toReal : ℝ) : EReal) = r :=
      EReal.coe_toReal (lt_top_iff_ne_top.mp hr_top) hr_ne_bot
    have hyz :
        ∑ j, G j (y j) ≤ ∑ j, G j (z j) := by
      -- Rewrite the global minimizer inequality using the separable decomposition.
      rw [← separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := y),
        ← separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := z)]
      exact hy_univ z
    have hsum_y :
        ∑ j, G j (y j) = G i (y i) + r := by
      -- Split the finite sum into the `i`-th coordinate plus the unchanged remainder.
      calc
        ∑ j, G j (y j) = G i (y i) + Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j)) := by
          symm
          exact Finset.add_sum_erase Finset.univ (fun j ↦ G j (y j)) (Finset.mem_univ i)
        _ = G i (y i) + r := by simp [r]
    have hsum_z_rest :
        Finset.sum (Finset.univ.erase i) (fun j ↦ G j (z j)) =
          Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j)) := by
      -- Away from the updated coordinate, the new point has the same coordinates as `y`.
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [z, Function.update, hj_ne]
    have hsum_z :
        ∑ j, G j (z j) = G i u + r := by
      -- The update point changes only the `i`-th coordinate, so the remainder is identical.
      calc
        ∑ j, G j (z j) = G i (z i) + Finset.sum (Finset.univ.erase i) (fun j ↦ G j (z j)) := by
          symm
          exact Finset.add_sum_erase Finset.univ (fun j ↦ G j (z j)) (Finset.mem_univ i)
        _ = G i u + Finset.sum (Finset.univ.erase i) (fun j ↦ G j (z j)) := by
          simp [z, Function.update]
        _ = G i u + Finset.sum (Finset.univ.erase i) (fun j ↦ G j (y j)) := by
          rw [hsum_z_rest]
        _ = G i u + r := by simp [r]
    have hcancel :
        G i (y i) + ((r.toReal : ℝ) : EReal) ≤
          G i u + ((r.toReal : ℝ) : EReal) := by
      simpa [hsum_y, hsum_z, hr_coe] using hyz
    -- Cancel the common finite remainder to recover the coordinatewise minimizing inequality.
    exact ((EReal.addLECancellable_coe r.toReal).add_le_add_iff_right).mp hcancel
  · intro hy
    rw [isMinOn_univ_iff]
    intro z
    have hy_univ : ∀ i u, G i (y i) ≤ G i u := by
      intro i u
      exact isMinOn_univ_iff.mp (hy i) u
    -- Sum the coordinatewise minimizing inequalities to recover the product-space minimizer.
    rw [separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := y),
      separable_proximal_objective_eq_sum_coordinate_objectives (f := f) (x := x) (y := z)]
    exact Finset.sum_le_sum (fun i hi ↦ hy_univ i (z i))

/-- The proximal set of a proper separable sum on a finite L² product consists of the points whose coordinates belong to the coordinate proximal sets. -/
theorem prox_separableSum_eq_coordinatewise
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x : PiLp (2 : ENNReal) E) :
    prox[PiLp.separableSum f] x = {y : PiLp (2 : ENNReal) E | ∀ i, y i ∈ prox[f i] (x i)} := by
  ext y
  -- Rewrite both sides as global minimizer statements and separate the finite sum by coordinates.
  rw [mem_proximal_mapping_iff,
    isMinOn_proximal_objective_separable_iff (f := f) (hf_proper := hf_proper) (x := x) (y := y)]
  simp [mem_proximal_mapping_iff]

/-- A point belongs to the proximal set of a proper finite separable sum if and only if each coordinate belongs to the corresponding coordinate proximal set. -/
@[simp] theorem mem_prox_separableSum_iff
    {f : ∀ i, E i → EReal} (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    {x y : PiLp (2 : ENNReal) E} :
    y ∈ prox[PiLp.separableSum f] x ↔ ∀ i, y i ∈ prox[f i] (x i) := by
  rw [prox_separableSum_eq_coordinatewise f hf_proper x]
  rfl

/-- For proper extended-real coordinate functions on a finite L² product, the proximal set
of their separable sum at `x` equals `{y}` if and only if each coordinate proximal set at
`x i` equals `{y i}`. -/
theorem prox_separableSum_eq_singleton_iff_coordinatewise
    (f : ∀ i, E i → EReal) (hf_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (x y : PiLp (2 : ENNReal) E) :
    prox[PiLp.separableSum f] x = {y} ↔
      ∀ i : ι, prox[f i] (x i) = {y i} := by
  classical
  rw [prox_separableSum_eq_coordinatewise f hf_proper x]
  constructor
  · intro h i
    have hy : ∀ j : ι, y j ∈ prox[f j] (x j) := by
      intro j
      have : y ∈ ({y} : Set (PiLp (2 : ENNReal) E)) := by simp
      rw [← h] at this
      exact this j
    ext u
    constructor
    · intro hu
      let z : PiLp (2 : ENNReal) E := WithLp.toLp 2 (Function.update (fun j ↦ y j) i u)
      have hz : z ∈ ({v : PiLp (2 : ENNReal) E | ∀ j, v j ∈ prox[f j] (x j)} : Set _) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simpa [z, Function.update] using hu
        · simpa [z, Function.update, hj] using hy j
      have hz' : z = y := by
        have : z ∈ ({y} : Set (PiLp (2 : ENNReal) E)) := by rw [← h]; exact hz
        simpa using this
      have : z i = y i := congrArg (fun v : PiLp (2 : ENNReal) E ↦ v i) hz'
      simpa [z, Function.update] using this
    · intro hu
      rw [hu]
      exact hy i
  · intro h
    ext z
    constructor
    · intro hz
      have hz_eq : z = y := by
        ext i
        have : z i ∈ prox[f i] (x i) := hz i
        simpa [h i] using this
      simp [hz_eq]
    · intro hz
      rw [Set.mem_singleton_iff.mp hz]
      intro i
      simp [h i]
