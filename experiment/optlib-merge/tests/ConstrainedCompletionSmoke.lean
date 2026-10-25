import ReasLib.Optimization.Constraints.FeasibleSet
import «experiment».«optlib-merge».tests.ConstrainedCompletionRecovery
import Mathlib.Tactic
open Set Filter
open scoped Topology

-- No completeness or finite dimensionality; the two affine families are infinite.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {x v : E} (hD : D ∈ 𝓝 x) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, x + t • v ∈ D := by
  let a : ℕ → E →ᵃ[ℝ] ℝ := fun _ => AffineMap.const ℝ E (0 : ℝ)
  let g : Fin 0 → E → ℝ := fun i => Fin.elim0 i
  obtain ⟨δ, hδ, hray⟩ := exists_pos_forall_mem_feasible_ray a a g hD
    (by intro i; rfl) (by intro i; simp [a]) (by intro i; rfl)
    (by intro i; simp [a]) (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
  exact ⟨δ, hδ, fun t ht => (hray t ht).1⟩

-- Zero direction, a non-affine inactive constraint, and the closed right endpoint.
example : ∃ δ > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) δ,
    (0 : ℝ) + t • (0 : ℝ) ∈ (Set.univ : Set ℝ) ∧
      0 < ((0 : ℝ) + t • (0 : ℝ)) ^ 2 + 1 := by
  let a : Fin 0 → ℝ →ᵃ[ℝ] ℝ := fun i => Fin.elim0 i
  let g : Fin 1 → ℝ → ℝ := fun _ y => y ^ 2 + 1
  obtain ⟨δ, hδ, hray⟩ := exists_pos_forall_mem_feasible_ray
    (s := (Set.univ : Set ℝ)) (x := (0 : ℝ)) (v := (0 : ℝ)) a a g Filter.univ_mem
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (by intro i; exact Fin.elim0 i)
    (by intro i; fun_prop) (by intro i; norm_num [g])
  exact ⟨δ, hδ, fun t ht => ⟨(hray t ht).1, (hray t ht).2.2.2 0⟩⟩
