/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Meromorphic.Conjugation
public import ReasLib.NumberTheory.LSeries.RiemannXi
public import ReasLib.NumberTheory.LSeries.ZetaStripBounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Counting zeta zeros in rectangles

The counting functions use open height intervals and retain multiplicity.
The same zeros index the product for ξ. Every nonreal zero of ζ lies in
the open critical strip and complex conjugation preserves its order.
-/

@[expose] public section

noncomputable section

open Complex Filter ComplexConjugate

namespace riemannZeta

theorem order_conj (z : ℂ) : order (conj z) = order z := by
  rw [order, order, meromorphicOrderAt_conj_of_commute meromorphic riemannZeta_conj]

/-- Distinct points. Multiplicities in sums are given by `order`. -/
abbrev NontrivialZero := {z : ℂ // riemannXi z = 0}

theorem NontrivialZero.strip (ρ : NontrivialZero) : (ρ : ℂ).re ∈ Set.Ioo (0 : ℝ) 1 :=
  (riemannXi_eq_zero_iff.mp ρ.property).1

theorem NontrivialZero.zero (ρ : NontrivialZero) : riemannZeta ρ = 0 :=
  (riemannXi_eq_zero_iff.mp ρ.property).2

theorem NontrivialZero.one_le_order (ρ : NontrivialZero) : (1 : ℝ) ≤ order ρ := by
  exact_mod_cast one_le_order_of_zero ρ.zero

namespace NontrivialZero

/-- Conjugation swaps the two open half-planes. -/
def conjugate (ρ : NontrivialZero) : NontrivialZero :=
  ⟨conj (ρ : ℂ), riemannXi_eq_zero_iff.mpr
    ⟨by simpa using ρ.strip, by rw [riemannZeta_conj, ρ.zero, map_zero]⟩⟩

/-- The functional equation about `1/2`. -/
def reflect (ρ : NontrivialZero) : NontrivialZero :=
  ⟨1 - (ρ : ℂ), by rw [riemannXi_one_sub, ρ.property]⟩

@[simp] theorem coe_conjugate (ρ : NontrivialZero) : (ρ.conjugate : ℂ) = conj (ρ : ℂ) := rfl
@[simp] theorem coe_reflect (ρ : NontrivialZero) : (ρ.reflect : ℂ) = 1 - (ρ : ℂ) := rfl

@[simp] theorem conjugate_conjugate (ρ : NontrivialZero) : ρ.conjugate.conjugate = ρ :=
  Subtype.ext (by simp)

@[simp] theorem reflect_reflect (ρ : NontrivialZero) : ρ.reflect.reflect = ρ :=
  Subtype.ext (by simp)

theorem conjugate_reflect (ρ : NontrivialZero) :
    ρ.reflect.conjugate = ρ.conjugate.reflect := Subtype.ext (by simp)

@[simp] theorem order_conjugate (ρ : NontrivialZero) : order ρ.conjugate = order ρ :=
  order_conj _

theorem conjugate_eq_reflect_iff (ρ : NontrivialZero) :
    ρ.conjugate = ρ.reflect ↔ (ρ : ℂ).re = 1 / 2 := by
  rw [Subtype.ext_iff, coe_conjugate, coe_reflect, Complex.ext_iff]
  simp only [conj_re, conj_im, sub_re, one_re, sub_im, one_im, zero_sub, and_true]
  constructor <;> intro h <;> linarith

end NontrivialZero

/-- Any bounded interval of heights contains only finitely many nontrivial zeros. -/
theorem finite_height (T : ℝ) : {ρ : NontrivialZero | |(ρ : ℂ).im| ≤ T}.Finite := by
  refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.coe_injective)
  refine (finite_zeroes_inter (isCompact_closedBall (0 : ℂ) (T + 1))).subset ?_
  rintro _ ⟨ρ, (hρ : |(ρ : ℂ).im| ≤ T), rfl⟩
  refine ⟨?_, ρ.zero⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos ρ.strip.1]
  linarith [ρ.strip.2]

instance : Countable NontrivialZero := by
  refine Set.countable_univ_iff.mp ?_
  refine (Set.countable_iUnion (fun n : ℕ ↦ (finite_height n).countable)).mono ?_
  intro ρ _
  exact Set.mem_iUnion.mpr ⟨⌈|(ρ : ℂ).im|⌉₊, Nat.le_ceil |(ρ : ℂ).im|⟩

def zeroes_rect (I J : Set ℝ) : Set ℂ :=
  {s : ℂ | s.re ∈ I ∧ s.im ∈ J ∧ s ∈ zeroes}

lemma zeroes_rect_eq (I J : Set ℝ) :
    zeroes_rect I J = (Complex.re ⁻¹' I ∩ Complex.im ⁻¹' J) ∩ zeroes := by
  ext x; simp only [zeroes_rect, Set.mem_ofPred_eq, Set.mem_inter_iff,
    Set.mem_preimage, and_assoc]

lemma zeroes_rect_disjoint₁ (I₁ I₂ J : Set ℝ) (h : Disjoint I₁ I₂) :
    Disjoint (zeroes_rect I₁ J) (zeroes_rect I₂ J) :=
  fun _ h1 h2 _ hs ↦ False.elim <| (Set.disjoint_left.1 h) (h1 hs).1 (h2 hs).1

lemma zeroes_rect_union (I₁ I₂ J : Set ℝ) :
    (zeroes_rect I₁ J) ∪ (zeroes_rect I₂ J) = zeroes_rect (I₁ ∪ I₂) J := by
  ext x; simp only [zeroes_rect, Set.mem_union, Set.mem_ofPred_eq]; tauto

def zeroes_sum {α : Type*} [RCLike α]
    (I J : Set ℝ) (f : ℂ → α) : α :=
  ∑' ρ : riemannZeta.zeroes_rect I J, (f ρ) * (riemannZeta.order ρ)

def RH_up_to (T : ℝ) : Prop :=
  IsEmpty (riemannZeta.zeroes_rect (Set.Ioo 0.5 1) (Set.Icc 0 T))

def N (T : ℝ) : ℝ := zeroes_sum Set.univ (Set.Ioo 0 T) (fun _ ↦ 1)

def N' (σ T : ℝ) : ℝ := zeroes_sum (Set.Ioo σ 1) (Set.Ioo 0 T) 1

/-- The open critical strip contains every zero in any rectangle avoiding
height zero. This identifies the index with the one used for the ξ divisor. -/
def zeroesRectEquiv {I J : Set ℝ} (hj : 0 ∉ J) :
    zeroes_rect I J ≃ {ρ : NontrivialZero // (ρ : ℂ).re ∈ I ∧ (ρ : ℂ).im ∈ J} where
  toFun z := ⟨⟨z, riemannXi_eq_zero_iff.mpr
    ⟨re_mem_Ioo_of_zero_of_im_ne_zero z.property.2.2 (fun e ↦ hj (e ▸ z.property.2.1)),
      z.property.2.2⟩⟩, z.property.1, z.property.2.1⟩
  invFun ρ := ⟨ρ.val, ρ.property.1, ρ.property.2, ρ.val.zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem zeroes_sum_eq_tsum {I J : Set ℝ} (hj : 0 ∉ J) {α : Type*} [RCLike α] (g : ℂ → α) :
    zeroes_sum I J g =
      ∑' ρ : {ρ : NontrivialZero // (ρ : ℂ).re ∈ I ∧ (ρ : ℂ).im ∈ J},
        (order ρ.val : α) * g ρ.val := by
  rw [← (zeroesRectEquiv hj).tsum_eq]
  exact tsum_congr fun _ ↦ mul_comm _ _

theorem finite_zeroes_rect (I : Set ℝ) (T : ℝ) : (zeroes_rect I (Set.Ioo 0 T)).Finite := by
  have h : Finite {ρ : NontrivialZero // (ρ : ℂ).re ∈ I ∧ (ρ : ℂ).im ∈ Set.Ioo 0 T} :=
    Set.finite_coe_iff.mpr ((finite_height T).subset fun ρ hρ ↦
      show |(ρ : ℂ).im| ≤ T by rw [abs_of_pos hρ.2.1]; exact hρ.2.2.le)
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (zeroesRectEquiv
    (show (0 : ℝ) ∉ Set.Ioo 0 T by simp)).symm)

theorem zeroes_sum_eq_toFinset_sum {α : Type*} [RCLike α] {I J : Set ℝ} (g : ℂ → α)
    (hfin : (zeroes_rect I J).Finite) :
    zeroes_sum I J g = ∑ z ∈ hfin.toFinset, g z * (order z : α) := by
  rw [zeroes_sum, ← Finset.tsum_subtype' hfin.toFinset
    (fun z ↦ g z * (order z : α)), hfin.coe_toFinset]

/-- Monotonicity in the rectangle for a nonnegative weight. -/
theorem zeroes_sum_mono {I I' J J' : Set ℝ} {g : ℂ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hI : I ⊆ I') (hJ : J ⊆ J') (hfin : (zeroes_rect I' J').Finite) :
    zeroes_sum I J g ≤ zeroes_sum I' J' g := by
  have hi : zeroes_rect I J ⊆ zeroes_rect I' J' :=
    fun _ h ↦ ⟨hI h.1, hJ h.2.1, h.2.2⟩
  rw [zeroes_sum_eq_toFinset_sum g (hfin.subset hi), zeroes_sum_eq_toFinset_sum g hfin]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · simpa only [Set.Finite.toFinset_subset_toFinset] using hi
  intro z hz _
  refine mul_nonneg (hg z) ?_
  exact_mod_cast order_nonneg (ne_one_of_zero (hfin.mem_toFinset.mp hz).2.2)

theorem N_mono : Monotone N :=
  fun _ t h ↦ zeroes_sum_mono (fun _ ↦ zero_le_one) (Set.Subset.refl _)
    (Set.Ioo_subset_Ioo_right h) (finite_zeroes_rect _ t)

theorem N'_mono {σ τ T U : ℝ} (hσ : τ ≤ σ) (hT : T ≤ U) : N' σ T ≤ N' τ U :=
  zeroes_sum_mono (g := 1) (fun _ ↦ zero_le_one) (Set.Ioo_subset_Ioo_left hσ)
    (Set.Ioo_subset_Ioo_right hT) (finite_zeroes_rect _ U)

theorem N'_le_N (σ T : ℝ) : N' σ T ≤ N T :=
  zeroes_sum_mono (g := 1) (fun _ ↦ zero_le_one) (Set.subset_univ _)
    (Set.Subset.refl _) (finite_zeroes_rect _ T)

theorem N'_nonneg (σ T : ℝ) : 0 ≤ N' σ T :=
  tsum_nonneg fun ρ ↦ mul_nonneg zero_le_one (by
    exact_mod_cast order_nonneg (ne_one_of_zero ρ.property.2.2))

theorem N_nonneg (T : ℝ) : 0 ≤ N T := (N'_nonneg 0 T).trans (N'_le_N 0 T)

theorem N'_eq_zero_iff {σ T : ℝ} :
    N' σ T = 0 ↔ IsEmpty (zeroes_rect (Set.Ioo σ 1) (Set.Ioo 0 T)) := by
  refine ⟨fun he ↦ ⟨fun ρ ↦ ?_⟩, fun h ↦ tsum_empty⟩
  let _ := (finite_zeroes_rect (Set.Ioo σ 1) T).fintype
  rw [N', zeroes_sum, tsum_fintype] at he
  have hm (z : zeroes_rect (Set.Ioo σ 1) (Set.Ioo 0 T)) : 0 < (1 : ℂ → ℝ) z * order z := by
    have ho : 1 ≤ (order z : ℝ) := by exact_mod_cast one_le_order_of_zero z.property.2.2
    simpa using zero_lt_one.trans_le ho
  exact (ne_of_gt (Finset.sum_pos (fun z _ ↦ hm z) ⟨ρ, Finset.mem_univ _⟩)) he

/-- A real-part restriction that holds for every zero at the selected heights
does not change the indexing set of a weighted sum. -/
theorem zeroes_rect_eq_of_re_mem {I J : Set ℝ}
    (hI : ∀ s : ℂ, riemannZeta s = 0 → s.im ∈ J → s.re ∈ I) :
    zeroes_rect I J = zeroes_rect Set.univ J := by
  ext s
  exact ⟨fun h ↦ ⟨Set.mem_univ _, h.2⟩, fun h ↦ ⟨hI s h.2.2 h.2.1, h.2⟩⟩

/-- No positive-height zeros are lost if they all lie to the right of `σ`. -/
theorem N'_eq_N_of_re_gt {σ T : ℝ}
    (hσ : ∀ s : ℂ, riemannZeta s = 0 → s.im ∈ Set.Ioo 0 T → σ < s.re) :
    N' σ T = N T := by
  unfold N' N zeroes_sum
  rw [zeroes_rect_eq_of_re_mem (I := Set.Ioo σ 1) (J := Set.Ioo 0 T) (fun s hz hi ↦
    ⟨hσ s hz hi, re_lt_one_of_zero hz⟩)]
  rfl

/-- The two counting conventions agree for every height. -/
theorem N'_zero_eq_N (T : ℝ) : N' 0 T = N T :=
  N'_eq_N_of_re_gt fun _ hz hi ↦ (re_mem_Ioo_of_zero_of_im_ne_zero hz hi.1.ne').1

end riemannZeta

/-- A vertical strip to the right of the critical line is empty for
arbitrary sets of heights under the critical-line hypothesis. -/
theorem RiemannHypothesis.zeroes_rect_isEmpty (h : RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 ≤ σ) (J : Set ℝ) :
    IsEmpty (riemannZeta.zeroes_rect (Set.Ioo σ 1) J) :=
  ⟨fun ⟨s, ⟨hs, _⟩, _, hz⟩ ↦ riemannHypothesis_iff_nonvanishing.mp h s (hσ.trans_lt hs) hz⟩

/-- It suffices to check the finite-height condition on any unbounded
sequence of heights. Conjugation covers the lower half-plane. -/
theorem riemannHypothesis_iff_frequently_RH_up_to :
    RiemannHypothesis ↔ ∃ᶠ T in atTop, riemannZeta.RH_up_to T := by
  refine ⟨fun h ↦ (Eventually.of_forall fun T ↦
    h.zeroes_rect_isEmpty (σ := 0.5) (by norm_num) (Set.Icc 0 T)).frequently, fun h ↦ ?_⟩
  apply riemannHypothesis_iff_nonvanishing.mpr
  have key (s : ℂ) (hr : 1 / 2 < s.re) (hi : 0 ≤ s.im) : riemannZeta s ≠ 0 := by
    intro hz
    obtain ⟨T, ht, hT⟩ := (h.and_eventually (eventually_ge_atTop s.im)).exists
    exact ht.false ⟨s, ⟨by norm_num; linarith, riemannZeta.re_lt_one_of_zero hz⟩, ⟨hi, hT⟩, hz⟩
  intro s hs
  rcases le_total 0 s.im with hi | hi
  · exact key s hs hi
  simpa only [riemannZeta_conj, ne_eq, map_eq_zero] using
    key (conj s) hs (by simpa using hi)

theorem riemannHypothesis_iff_RH_up_to :
    RiemannHypothesis ↔ ∀ T : ℝ, riemannZeta.RH_up_to T :=
  ⟨fun h T ↦ h.zeroes_rect_isEmpty (σ := 0.5) (by norm_num) (Set.Icc 0 T), fun h ↦
    riemannHypothesis_iff_frequently_RH_up_to.mpr (Filter.Eventually.of_forall h).frequently⟩

/-- Even the open rectangles suffice. The real axis in the closed
height test is handled by the centered Abel estimate. -/
theorem riemannHypothesis_iff_frequently_N'_eq_zero :
    RiemannHypothesis ↔ ∃ᶠ T in atTop, riemannZeta.N' (1 / 2) T = 0 := by
  refine ⟨fun h ↦ (Eventually.of_forall fun T ↦ riemannZeta.N'_eq_zero_iff.mpr
    (h.zeroes_rect_isEmpty le_rfl (Set.Ioo 0 T))).frequently, fun h ↦ ?_⟩
  apply riemannHypothesis_iff_RH_up_to.mpr
  intro T
  obtain ⟨U, hu, htu⟩ := (h.and_eventually (eventually_gt_atTop T)).exists
  refine ⟨fun ⟨s, ⟨hs, hs'⟩, ⟨hi, ht⟩, hz⟩ ↦ ?_⟩
  have hs₀ : 1 / 2 < s.re := by norm_num at hs; linarith
  have hn := riemannZeta.im_ne_zero_of_mem_Ioo ⟨by linarith, hs'⟩ hz
  exact (riemannZeta.N'_eq_zero_iff.mp hu).false
    ⟨s, ⟨hs₀, hs'⟩, ⟨hi.lt_of_ne hn.symm, ht.trans_lt htu⟩, hz⟩
