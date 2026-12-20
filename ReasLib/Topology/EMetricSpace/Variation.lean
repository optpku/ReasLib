/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Comparison and finite changes of variation

Every point of a strictly increasing partition occurs in at most two
successive differences. The same estimate works for changes at interior
points, either endpoint, or a collection of both.
-/

public section

open Set
open scoped ENNReal

variable {α E : Type*} [LinearOrder α] {s t : Set α}

/-- Each modified value costs at most twice the distance moved. -/
theorem eVariationOn.le_add_sum_edist [PseudoEMetricSpace E] {f g : α → E}
    (D : Finset α) (he : EqOn f g (s \ ↑D)) :
    eVariationOn g s ≤ eVariationOn f s + 2 * ∑ x ∈ D, edist (g x) (f x) := by
  classical
  let d (x : α) := edist (g x) (f x)
  rw [eVariationOn_eq_strictMonoOn, two_mul]
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  let R := Finset.range n
  have aux (v : ℕ → α) (hv : InjOn v (↑R)) (hm : ∀ i ∈ R, v i ∈ s) :
      ∑ i ∈ R, d (v i) ≤ ∑ x ∈ D, d x := by
    rw [← Finset.sum_image hv]
    refine (Finset.sum_le_sum_of_subset (Finset.subset_union_left
      (s₁ := R.image v) (s₂ := D))).trans_eq ?_
    symm
    apply Finset.sum_subset Finset.subset_union_right
    intro x hx hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hx).resolve_right hn)
    simp only [d, he ⟨hm i hi, hn⟩, edist_self]
  have h₀ : ∀ i ∈ R, i ∈ Iic n := fun _ hi ↦ (Finset.mem_range.mp hi).le
  have h₁ : ∀ i ∈ R, i + 1 ∈ Iic n := fun _ hi ↦ Finset.mem_range.mp hi
  have hu' : InjOn (fun i ↦ u (i+1)) (↑R) :=
    fun i hi j hj hij ↦ Nat.succ.inj (hu.injOn (h₁ i hi) (h₁ j hj) hij)
  calc
    _ ≤ ∑ i ∈ R, (edist (f (u (i+1))) (f (u i)) + (d (u (i+1)) + d (u i))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (edist_triangle _ (f (u (i+1))) _).trans ?_
      refine (add_le_add le_rfl (edist_triangle _ (f (u i)) _)).trans ?_
      rw [edist_comm (f (u i)) (g (u i))]
      unfold d
      exact le_of_eq (by ac_rfl)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact add_le_add (sum_le_of_monotoneOn_Iic hu.monotoneOn hs)
        (add_le_add (aux _ hu' fun i hi ↦ hs _ (h₁ i hi))
          (aux _ (hu.injOn.mono fun {_} hi ↦ h₀ _ hi) fun i hi ↦ hs _ (h₀ i hi)))

theorem BoundedVariationOn.congr_of_finite [PseudoMetricSpace E] {f g : α → E}
    (hf : BoundedVariationOn f s) {D : Set α} (hD : D.Finite) (he : EqOn f g (s \ D)) :
    BoundedVariationOn g s := by
  classical
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ edist_ne_top _ _)⟩)
    (eVariationOn.le_add_sum_edist hD.toFinset (by simpa using he))

theorem BoundedVariationOn.union [PseudoEMetricSpace E] {f : α → E} {a : α}
    (hs : BoundedVariationOn f s) (ht : BoundedVariationOn f t)
    (hs' : IsGreatest s a) (ht' : IsLeast t a) : BoundedVariationOn f (s ∪ t) := by
  rw [BoundedVariationOn, eVariationOn.union _ hs' ht']
  exact ENNReal.add_ne_top.mpr ⟨hs, ht⟩

variable {F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F] {f : α → E}

/-- Ordered pairs suffice to compare the variations of maps with different codomains. -/
theorem eVariationOn.le_of_edist_le {g : α → F}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → edist (f x) (f y) ≤ edist (g x) (g y)) :
    eVariationOn f s ≤ eVariationOn g s := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_le hu hs)
  rw [edist_comm, edist_comm (g _)]
  exact h _ (hs _) _ (hs _) (hu (Nat.le_succ i))

/-- A monotone scalar control on a single interval bounds the length there. -/
theorem eVariationOn.Icc_le_of_edist_le {v : α → ℝ} {a b : α}
    (hab : a ≤ b) (hv : MonotoneOn v (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      edist (f x) (f y) ≤ ENNReal.ofReal (v y - v x)) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (v b - v a) := by
  have he := hv.eVariationOn_eq (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [inter_self] at he
  refine le_trans (le_of_edist_le ?_) he.le
  intro x hx y hy hxy
  rw [edist_comm (v x), edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hv hx hy hxy))]
  exact h x hx y hy hxy

theorem LipschitzOnWith.eVariationOn_Icc_le {γ : ℝ → E} {K : NNReal} {a b : ℝ}
    (h : LipschitzOnWith K γ (Icc a b)) :
    eVariationOn γ (Icc a b) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  simpa only [Function.comp_id, eVariationOn_id_Icc] using h.comp_eVariationOn_le (mapsTo_id _)
