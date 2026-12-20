/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The limit functional on convergent bounded sequences

`lp.convergentSubmodule` consists of the real sequences in `ℓ^∞` that have an ordinary
limit. The limit defines a continuous real-linear functional `lp.convergentLimitCLM`
on this subspace because its absolute value is bounded by the supremum norm.
`lp.convergentLimitCLM_apply_of_tendsto` computes the functional from any proof
that the underlying sequence tends to a given real number.
-/

public section

open Filter
open scoped ENNReal lp Topology

noncomputable section

namespace lp

/-- The zero bounded sequence converges to `0`. -/
private theorem convergentBoundedSequence_zero :
    ∃ l : ℝ, Tendsto (fun n ↦ (0 : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 l) := by
  -- The zero bounded sequence is the constant zero sequence.
  refine ⟨0, ?_⟩
  change Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)
  exact tendsto_const_nhds

/-- The sum of two convergent bounded sequences is convergent. -/
private theorem convergentBoundedSequence_add
    {x y : ℓ^∞(ℕ, ℝ)}
    (hx : ∃ l : ℝ, Tendsto (fun n ↦ x n) atTop (𝓝 l))
    (hy : ∃ l : ℝ, Tendsto (fun n ↦ y n) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n ↦ (x + y) n) atTop (𝓝 l) := by
  rcases hx with ⟨lx, hx⟩
  rcases hy with ⟨ly, hy⟩
  -- Limits add pointwise, so the bounded sum converges to `lx + ly`.
  exact ⟨lx + ly, by simpa using hx.add hy⟩

/-- Scalar multiples of convergent bounded sequences remain convergent. -/
private theorem convergentBoundedSequence_smul
    (c : ℝ) {x : ℓ^∞(ℕ, ℝ)}
    (hx : ∃ l : ℝ, Tendsto (fun n ↦ x n) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n ↦ (c • x) n) atTop (𝓝 l) := by
  rcases hx with ⟨l, hx⟩
  -- Scalar multiplication is continuous, so the scalar multiple converges to `c • l`.
  exact ⟨c • l, by simpa using hx.const_smul c⟩

/-- The subspace of convergent bounded real sequences inside `ℓ^∞(ℕ, ℝ)`. -/
def convergentSubmodule : Submodule ℝ (ℓ^∞(ℕ, ℝ)) where
  carrier := {x | ∃ l : ℝ, Tendsto (fun n ↦ x n) atTop (𝓝 l)}
  zero_mem' := convergentBoundedSequence_zero
  add_mem' := fun {_} {_} hx hy ↦ convergentBoundedSequence_add hx hy
  smul_mem' := fun c {_} hx ↦ convergentBoundedSequence_smul c hx

/-- A bounded real sequence belongs to the convergent submodule exactly when it has an
ordinary limit. -/
theorem mem_convergentSubmodule {x : ℓ^∞(ℕ, ℝ)} :
    x ∈ convergentSubmodule ↔ ∃ l : ℝ, Tendsto (fun n ↦ x n) atTop (𝓝 l) :=
  Iff.rfl

/-- The chosen ordinary limit of a convergent bounded sequence. -/
private def convergentLimit
    (x : convergentSubmodule) : ℝ :=
  Classical.choose (show ∃ l : ℝ, Tendsto (fun n ↦ (x : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 l) from x.2)

/-- The chosen limit really is a limit of the underlying sequence. -/
private theorem convergentLimit_spec
    (x : convergentSubmodule) :
    Tendsto (fun n ↦ (x : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 (convergentLimit x)) :=
  Classical.choose_spec
    (show ∃ l : ℝ, Tendsto (fun n ↦ (x : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 l) from x.2)

/-- Any other proven limit agrees with the chosen one. -/
private theorem convergentLimit_eq_of_tendsto
    (x : convergentSubmodule) {l : ℝ}
    (hx : Tendsto (fun n ↦ (x : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 l)) :
    convergentLimit x = l := by
  -- Limits in `ℝ` are unique, so the chosen limit must equal `l`.
  exact tendsto_nhds_unique (convergentLimit_spec x) hx

/-- The chosen limit is additive on convergent bounded sequences. -/
private theorem convergentLimit_add
    (x y : convergentSubmodule) :
    convergentLimit (x + y) = convergentLimit x + convergentLimit y := by
  -- The sum sequence converges to the sum of the chosen limits.
  apply convergentLimit_eq_of_tendsto
  simpa using (convergentLimit_spec x).add (convergentLimit_spec y)

/-- The chosen limit is homogeneous on convergent bounded sequences. -/
private theorem convergentLimit_smul
    (c : ℝ) (x : convergentSubmodule) :
    convergentLimit (c • x) = c • convergentLimit x := by
  -- Scalar multiplication commutes with taking the limit.
  apply convergentLimit_eq_of_tendsto
  simpa using (convergentLimit_spec x).const_smul c

/-- The limit of a convergent bounded sequence is bounded by its `ℓ^∞`
norm. -/
private theorem convergentLimitNormLe
    (x : convergentSubmodule) :
    ‖convergentLimit x‖ ≤ ‖(x : ℓ^∞(ℕ, ℝ))‖ := by
  -- Each coordinate is bounded by the `ℓ^∞` norm, and the inequality survives the limit.
  exact le_of_tendsto' (convergentLimit_spec x).norm fun n ↦
    lp.norm_apply_le_norm ENNReal.top_ne_zero (x : ℓ^∞(ℕ, ℝ)) n

/-- The continuous linear functional sending a convergent bounded
sequence to its limit. -/
def convergentLimitCLM :
    StrongDual ℝ convergentSubmodule :=
  LinearMap.mkContinuous
    { toFun := convergentLimit
      map_add' := convergentLimit_add
      map_smul' := convergentLimit_smul }
    1
    fun x ↦ by
      -- The operator norm is controlled by the sup norm estimate on the limit.
      simpa [one_mul] using convergentLimitNormLe x

/-- Evaluating the limit functional returns the chosen limit. -/
private theorem limitOnConvergentBoundedSequenceSubmodule_apply
    (x : convergentSubmodule) :
    convergentLimitCLM x = convergentLimit x :=
  rfl

/-- The limit functional evaluates to `l` whenever the underlying bounded sequence
converges to `l`. -/
theorem convergentLimitCLM_apply_of_tendsto (x : convergentSubmodule) {l : ℝ}
    (hx : Tendsto (fun n ↦ (x : ℓ^∞(ℕ, ℝ)) n) atTop (𝓝 l)) :
    convergentLimitCLM x = l :=
  (limitOnConvergentBoundedSequenceSubmodule_apply x).trans
    (convergentLimit_eq_of_tendsto x hx)

end lp
