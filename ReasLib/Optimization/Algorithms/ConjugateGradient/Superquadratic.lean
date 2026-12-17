/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Restart

/-! # Sufficient conditions for an all-index n-step superquadratic rate

The linear part of the residual must have a little-o quadratic remainder in this
argument. A comparison within each restart cycle transfers the estimate to windows
that start strictly after the restart. -/

open Filter Topology Metric

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {F : E → E} {z : E}

/-- If the derivative of the linearisation vanishes, the quadratic remainder
is little-o of the squared distance. -/
theorem flat_error (hF : ContDiffAt ℝ 2 F z) (hz : F z = 0)
    (hflat : fderiv ℝ (fderiv ℝ F) z = 0) :
    (fun x => F x - fderiv ℝ F z (x - z)) =o[𝓝 z] (fun x => ‖x - z‖ ^ 2) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro K hk
  have hb := hd.hasFDerivAt.isLittleO.def hk
  simp only [hflat, zero_apply, sub_zero] at hb
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hF.eventually (by decide)).and hb)
  filter_upwards [closedBall_mem_nhds z hr] with x hx
  have hs : closedBall z ‖x - z‖ ⊆ closedBall z r :=
    closedBall_subset_closedBall (by simpa [mem_closedBall, dist_eq_norm] using hx)
  have hbound (t : E) (ht : t ∈ closedBall z ‖x - z‖) :
      ‖fderiv ℝ F t - fderiv ℝ F z‖ ≤ K * ‖x - z‖ :=
    (h (hs ht)).2.trans (mul_le_mul_of_nonneg_left
      (by simpa only [mem_closedBall, dist_eq_norm] using ht) hk.le)
  have he := (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun t ht => (h (hs ht)).1.differentiableAt (by norm_num)) hbound
    (mem_closedBall_self (norm_nonneg _))
    (show x ∈ closedBall z ‖x - z‖ by simp [mem_closedBall, dist_eq_norm])
  simpa [hz, pow_two, mul_assoc] using he

variable {q m B : ℝ} {n r : ℕ} {X D : ℕ → E} {α : ℕ → ℝ}

/-- Uniformly small model errors give a little-o estimate at the restart indices. -/
theorem restart_littleO [Module.Finite ℝ E]
    (hn : Module.finrank ℝ E ≤ n) (hr : 0 < r) (hq : |q| ≤ 1)
    (hF : ContDiffAt ℝ 2 F z) (hz : F z = 0) (hm : 0 < m)
    (hp : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ F z v, v⟫)
    (hs : ∀ u v, ⟪fderiv ℝ F z u, v⟫ = ⟪u, fderiv ℝ F z v⟫)
    (hb : 0 ≤ B) (hmon : ∀ i j, i ≤ j → ‖X j - z‖ ^ 2 ≤ B * ‖X i - z‖ ^ 2)
    (hflat : (fun i => F (X i) - fderiv ℝ F z (X i - z)) =o[atTop]
      (fun i => ‖X i - z‖ ^ 2))
    (ht : Tendsto X atTop (𝓝 z)) (hnz : ∀ i, F (X i) ≠ 0)
    (hstep : ∀ i, X (i + 1) = X i + α i • D i)
    (hort : ∀ i, ⟪F (X (i + 1)), D i⟫ = 0)
    (hstart : ∀ k, D (k * r) = -F (X (k * r)))
    (hdir : ∀ k i, i + 1 < n → D (k * r + (i + 1)) =
      direction q (F (X (k * r + i))) (D (k * r + i)) (F (X (k * r + (i + 1))))) :
    (fun k => X (k * r + n) - z) =o[atTop] (fun k => dist (X (k * r)) z ^ 2) := by
  obtain ⟨K, hk, hloc⟩ := exists_localBounds hF hz hm hp
  let L := max (max (1 / m) (1 + ‖fderiv ℝ F z‖ / m)) (max (K * ((B + 1) * K)) ((B + 2) * K))
  obtain ⟨C, hc, h⟩ := exists_endpoint_bound hm hp hs hq
    (show 1 / m ≤ L from le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_left (le_max_right _ _)) hn
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro η hη
  let t := η / (K * C * (2 * B) + 1)
  have ht' : 0 < t := by unfold t; positivity
  have hsmall : K * C * (2 * B) * t ≤ η := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht'.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 ((ht.eventually hloc).and (hflat.def ht'))
  filter_upwards [eventually_ge_atTop k₀] with k hk₀
  have hidx (i : ℕ) := hk₀.trans ((Nat.le_mul_of_pos_right k hr).trans (Nat.le_add_right _ i))
  have hlocal (i : ℕ) (_ : i ≤ n) : LocalBounds F z K (X (k * r + i)) := (h₀ _ (hidx i)).1
  have b := block_of_localBounds (X := fun i => X (k * r + i))
    (D := fun i => D (k * r + i)) (α := fun i => α (k * r + i)) hk hb
    (show K * ((B + 1) * K) ≤ L from le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) (hstart k) hlocal
    (fun i _ => by simpa only [Nat.add_assoc] using hstep (k * r + i))
    (fun i _ => by simpa only [Nat.add_assoc] using hort (k * r + i)) (hdir k)
    (fun i _ => hnz _) (fun i j hij => hmon _ _ (Nat.add_le_add_left hij _))
  have hsmall' (i : ℕ) :
      ‖F (X (k * r + i)) - fderiv ℝ F z (X (k * r + i) - z)‖ ≤
        t * (B * ‖X (k * r) - z‖ ^ 2) := by
    have hu := (h₀ _ (hidx i)).2
    simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (hmon _ _ (Nat.le_add_right _ _)) ht'.le)
  have b' : Block (fderiv ℝ F z) q L (2 * t * (B * ‖X (k * r) - z‖ ^ 2)) n
      (F ∘ fun i => X (k * r + i)) (fun i => D (k * r + i)) (fun i => α (k * r + i)) := by
    refine ⟨b.start, b.orth, b.dir, b.growth, b.bounded, ?_⟩
    intro i _
    simp only [Function.comp_apply]
    have e : X (k * r + (i + 1)) - z = X (k * r + i) - z + α (k * r + i) • D (k * r + i) := by
      rw [← Nat.add_assoc, hstep]
      abel
    have hsub := (norm_sub_le _ _).trans (add_le_add (hsmall' (i + 1)) (hsmall' i))
    rw [e, map_add, map_smul] at hsub
    convert! hsub using 1
    · congr 1
      abel
    · ring
  have hend := h (by positivity) b'
  refine (hlocal n le_rfl).lower.trans ((mul_le_mul_of_nonneg_left hend hk).trans ?_)
  simp only [dist_eq_norm, Real.norm_eq_abs, abs_pow, abs_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))
  exact le_of_eq (by ring)

omit [InnerProductSpace ℝ E] in
/-- Extend an estimate along restart indices to arbitrary indices. The comparison
inside the current cycle involves the two starting errors only. -/
theorem all_indices_of_restart_littleO {A : ℝ} (hr : 0 < r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hmon : ∀ i j, i ≤ j → ‖X j - z‖ ^ 2 ≤ B * ‖X i - z‖ ^ 2)
    (hcycle : ∀ᶠ k in atTop, ‖X (k / r * r) - z‖ ^ 2 ≤ A * ‖X k - z‖ ^ 2)
    (h : (fun k => X (k * r + n) - z) =o[atTop] (fun k => dist (X (k * r)) z ^ 2)) :
    (fun k => X (k + n) - z) =o[atTop] (fun k => dist (X k) z ^ 2) := by
  refine Asymptotics.isLittleO_iff.mpr ?_
  intro η hη
  let t := η / ((B + 1) * A + 1)
  have ht : 0 < t := by unfold t; positivity
  have hs : t * ((B + 1) * A) ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 (h.def ht)
  filter_upwards [hcycle, eventually_ge_atTop (k₀ * r)] with k hk hk₀
  have he := h₀ (k / r) ((Nat.le_div_iff_mul_le hr).mpr hk₀)
  simp only [dist_eq_norm, Real.norm_eq_abs, abs_pow, abs_norm] at he ⊢
  have hnorm : ‖X (k + n) - z‖ ≤ (B + 1) * ‖X (k / r * r + n) - z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (hmon _ _ (Nat.add_le_add_right (Nat.div_mul_le_self k r) n)).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  calc
    _ ≤ (B + 1) * (t * (A * ‖X k - z‖ ^ 2)) :=
      hnorm.trans (mul_le_mul_of_nonneg_left
        (he.trans (mul_le_mul_of_nonneg_left hk ht.le)) (by positivity))
    _ = t * ((B + 1) * A) * ‖X k - z‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg _)

end NonlinearCG

end
