import ReasLib
import experiment.«optlib-merge».tests.ImageLiminfRecovery
noncomputable section
open Set Filter Topology OptlibRecovery.ImageLiminf

example (f : ℕ → ℝ) (hl : BddBelow (range f)) (hu : BddAbove (range f)) :
    (bounded_liminf hl hu).x = f := rfl

example : lim_inf (bounded_liminf (f := fun _ : ℕ => (7 : ℝ))
    (by exact ⟨7, by simp⟩) (by exact ⟨7, by simp⟩)) = 7 := by
  rw [lim_inf_eq_filter_liminf]
  change Filter.liminf (fun _ : ℕ => (7 : ℝ)) atTop = 7
  exact Filter.liminf_const (f := (atTop : Filter ℕ)) (7 : ℝ)

-- Original hxα is a bound on tail infima, not a bound on the original sequence.
example : ∃A : real_liminf, (¬BddAbove (range A.x)) ∧ lim_inf A = 0 := by
  let x : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else (n : ℝ)
  have hx (n : ℕ) : 0 ≤ x n := by
    dsimp only [x]
    split_ifs <;> positivity
  have hl : BddBelow (range x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hx n⟩
  have ht (k : ℕ) : sInf {y | ∃n ≥ k, x n = y} = 0 := by
    apply le_antisymm
    · have he : x (2*k) = 0 := by simp [x]
      have hh : (0 : ℝ) ∈ {y | ∃n ≥ k, x n = y} :=
        ⟨2*k, by omega, he⟩
      exact csInf_le (f_BddBelow hl k) hh
    · apply le_csInf (show {y : ℝ | ∃n ≥ k, x n = y}.Nonempty from ⟨x k, k, le_rfl, rfl⟩)
      rintro y ⟨n, hn, rfl⟩
      exact hx n
  let A : real_liminf := ⟨x, hl, ⟨0, by rintro _ ⟨k, rfl⟩; exact (ht k).le⟩⟩
  refine ⟨A, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := hC (mem_range_self (2*n+1))
    change x (2*n+1) ≤ C at h
    simp [x, Nat.add_mod] at h
    nlinarith
  · rw [liminf_sup A]
    have ha : A.α = fun _ => (0 : ℝ) := funext ht
    rw [ha]
    simp

example (A : real_liminf) : Tendsto A.α atTop (𝓝 (Filter.liminf A.x atTop)) := by
  rw [←lim_inf_eq_filter_liminf A]
  exact lim_inf_def A
