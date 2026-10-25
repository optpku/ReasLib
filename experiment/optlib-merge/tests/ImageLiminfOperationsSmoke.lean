import ReasLib
import experiment.«optlib-merge».tests.ImageLiminfOperationsRecovery
noncomputable section
open Set Filter Topology OptlibRecovery.ImageLiminf

example (A B : real_liminf) (hA : BddAbove (range A.x)) (hB : BddAbove (range B.x)) :
    (add_real_liminf A B hA hB).x = A.x+B.x := rfl

-- A uniform lower comparison gives a lower bound on the chosen liminf without a global upper bound.
example (A : real_liminf) (c : ℝ) (h : ∀n, c ≤ A.x n) : c ≤ lim_inf A := by
  let B := bounded_liminf (f := fun _ : ℕ => c) (by exact ⟨c, by simp⟩) (by exact ⟨c, by simp⟩)
  have hc : lim_inf B = c := by
    rw [lim_inf_eq_filter_liminf]
    exact Filter.liminf_const (f := (atTop : Filter ℕ)) c
  simpa only [hc] using ge_of_liminf A B h

-- The superadditivity inequality may be strict: complementary 0/1 oscillations sum to 1.
example : ∃A B : real_liminf, ∃hA : BddAbove (range A.x), ∃hB : BddAbove (range B.x),
    lim_inf A+lim_inf B < lim_inf (add_real_liminf A B hA hB) := by
  let x : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else 1
  let y : ℕ → ℝ := fun n => if n % 2 = 0 then 1 else 0
  have hxn (n : ℕ) : 0 ≤ x n := by dsimp [x]; split_ifs <;> norm_num
  have hyn (n : ℕ) : 0 ≤ y n := by dsimp [y]; split_ifs <;> norm_num
  have hxu (n : ℕ) : x n ≤ 1 := by dsimp [x]; split_ifs <;> norm_num
  have hyu (n : ℕ) : y n ≤ 1 := by dsimp [y]; split_ifs <;> norm_num
  have hlx : BddBelow (range x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hxn n⟩
  have hly : BddBelow (range y) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hyn n⟩
  have hux : BddAbove (range x) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hxu n⟩
  have huy : BddAbove (range y) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hyu n⟩
  let A := bounded_liminf hlx hux
  let B := bounded_liminf hly huy
  have tail_zero (f : ℕ → ℝ) (hf : ∀n, 0 ≤ f n)
      (hz : ∀k, ∃n ≥ k, f n = 0) (k : ℕ) : sInf {z | ∃n ≥ k, f n = z} = 0 := by
    have hl : BddBelow (range f) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hf n⟩
    apply le_antisymm
    · exact csInf_le (f_BddBelow hl k) (hz k)
    · apply le_csInf (show {z : ℝ | ∃n ≥ k, f n = z}.Nonempty from ⟨f k, k, le_rfl, rfl⟩)
      rintro _ ⟨n, hn, rfl⟩
      exact hf n
  have ha : A.α = fun _ => (0 : ℝ) := by
    funext k
    exact tail_zero x hxn (fun k => ⟨2*k, by omega, by simp [x]⟩) k
  have hb : B.α = fun _ => (0 : ℝ) := by
    funext k
    exact tail_zero y hyn (fun k => ⟨2*k+1, by omega, by simp [y, Nat.add_mod]⟩) k
  have hs : (add_real_liminf A B hux huy).x = fun _ => (1 : ℝ) := by
    funext n
    change x n+y n = 1
    dsimp [x, y]
    split_ifs <;> norm_num
  have hsl : lim_inf (add_real_liminf A B hux huy) = 1 := by
    rw [lim_inf_eq_filter_liminf, hs]
    exact Filter.liminf_const (f := (atTop : Filter ℕ)) 1
  refine ⟨A, B, hux, huy, ?_⟩
  rw [liminf_sup A, liminf_sup B, ha, hb, hsl]
  norm_num
