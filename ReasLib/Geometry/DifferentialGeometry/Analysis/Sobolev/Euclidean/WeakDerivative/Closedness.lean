/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import ReasLib.MeasureTheory.Function.LpConvergence


noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- A weak partial derivative is determined by its restrictions to open sets
compactly contained in the domain. -/
theorem DeGiorgi.HasWeakPartialDeriv.of_forall_isCompact {d : ℕ}
    {i : Fin d} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U)
    (h : ∀ V K, IsOpen V → IsCompact K → V ⊆ K → K ⊆ U →
      DeGiorgi.HasWeakPartialDeriv i g f V) :
    DeGiorgi.HasWeakPartialDeriv i g f U := by
  apply DeGiorgi.hasWeakPartialDeriv_iff_integral.mpr
  intro φ hφ hc hs
  obtain ⟨K, hK, hφK, hKU⟩ := exists_compact_between hc hU hs
  exact DeGiorgi.hasWeakPartialDeriv_iff_integral.mp
    (h _ _ isOpen_interior hK interior_subset hKU) φ hφ hc hφK

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem hasWeakPartialDeriv_of_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {Ω : Set E}
    (i : Fin d)
    {u_n g_n : ℕ → E → ℝ}
    {u g : E → ℝ}
    (hu_n_lp : ∀ n, MemLp (u_n n) p (volume.restrict Ω))
    (hg_n_lp : ∀ n, MemLp (g_n n) p (volume.restrict Ω))
    (hu_lp : MemLp u p (volume.restrict Ω))
    (hg_lp : MemLp g p (volume.restrict Ω))
    (h_weak : ∀ n, DeGiorgi.HasWeakPartialDeriv i (g_n n) (u_n n) Ω)
    (h_u_tendsto : Tendsto
      (fun n => eLpNorm (fun x => u_n n x - u x) p (volume.restrict Ω))
      atTop (𝓝 0))
    (h_g_tendsto : Tendsto
      (fun n => eLpNorm (fun x => g_n n x - g x) p (volume.restrict Ω))
      atTop (𝓝 0)) :
    DeGiorgi.HasWeakPartialDeriv i g u Ω := by
  let _ : Fact (1 ≤ p) := ⟨hp_one⟩
  exact DeGiorgi.HasWeakPartialDeriv.of_tendstoInLp
    (tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hu_n_lp, hu_lp, h_u_tendsto⟩)
    (tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨hg_n_lp, hg_lp, h_g_tendsto⟩) h_weak

section ClosedGraph

omit [NeZero d]

variable {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "X" => Lp ℝ p (volume.restrict Ω)

/-- Weak differentiation has closed graph on Lᵖ, including the endpoint
exponents. The representatives need not converge pointwise. -/
theorem isClosed_setOf_hasWeakPartialDeriv (i : Fin d) :
    IsClosed {w : X × X | DeGiorgi.HasWeakPartialDeriv i w.2 w.1 Ω} := by
  apply IsSeqClosed.isClosed
  intro w v hw hlim
  exact hasWeakPartialDeriv_of_tendsto_eLpNorm (Fact.out : 1 ≤ p) i
    (fun n => Lp.memLp (w n).1) (fun n => Lp.memLp (w n).2)
    (Lp.memLp v.1) (Lp.memLp v.2) hw
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).1) v.1).mp
      ((continuous_fst.tendsto v).comp hlim))
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => (w n).2) v.2).mp
      ((continuous_snd.tendsto v).comp hlim))

/-- Stability under limits along an arbitrary nontrivial filter. -/
theorem hasWeakPartialDeriv_of_tendsto_Lp
    (i : Fin d) {A : Type*} {l : Filter A} [NeBot l] {U V : A → X} {u v : X}
    (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v))
    (hweak : ∀ᶠ a in l, DeGiorgi.HasWeakPartialDeriv i (V a) (U a) Ω) :
    DeGiorgi.HasWeakPartialDeriv i v u Ω :=
  (isClosed_setOf_hasWeakPartialDeriv i).mem_of_tendsto (hU.prodMk_nhds hV) hweak

/-- Weak differentiation commutes with any unconditionally convergent Lᵖ
series whose differentiated series also converges in Lᵖ. -/
theorem hasWeakPartialDeriv_of_hasSum_Lp {ι : Type*}
    {U V : ι → X} {u v : X} (i : Fin d)
    (hU : HasSum U u) (hV : HasSum V v)
    (h : ∀ a, DeGiorgi.HasWeakPartialDeriv i (V a) (U a) Ω) :
    DeGiorgi.HasWeakPartialDeriv i v u Ω := by
  refine hasWeakPartialDeriv_of_tendsto_Lp i hU hV (Eventually.of_forall fun s => ?_)
  have hp : 1 ≤ p := Fact.out
  have H := HasWeakDerivOn.finset_sum s
    (fun a _ => (Lp.memLp (U a)).locallyIntegrable hp)
    (fun a _ => (Lp.memLp (V a)).locallyIntegrable hp) (fun a _ => h a)
  have he (F : ι → X) : (fun x => ∑ j ∈ s, F j x) =ᵐ[volume.restrict Ω]
      ((∑ j ∈ s, F j : X) : E → ℝ) := by
    filter_upwards [Lp.coeFn_finsetSum s F] with x hx
    rw [hx, Finset.sum_apply]
  exact H.congr_ae (he U) (he V)

/-- A summable majorant of the order-k Sobolev norms propagates regularity
to an Lᵖ sum. The index type may be uncountable. -/
theorem MemWkp.of_hasSum {ι : Type*} {k : ℕ} {U : ι → X} {u : X} (hΩ : IsOpen Ω)
    (hs : HasSum U u) (hu : ∀ a, MemWkp k p (U a) Ω)
    {B : ι → ℝ} (hB : Summable B)
    (hb : ∀ a, iteratedWeakSobolevNorm k p (U a) Ω ≤ ENNReal.ofReal (B a)) :
    MemWkp k p u Ω := by
  have hp : 1 ≤ p := Fact.out
  induction k generalizing U u with
  | zero => exact Lp.memLp u
  | succ k ih =>
    let V (i : Fin d) (a : ι) : X := ((hu a).chosenWeakPartial_mem i).memLp.toLp _
    have he (i : Fin d) (a : ι) : V i a =ᵐ[volume.restrict Ω]
        chosenWeakPartialOrZero p i (U a) Ω := MemLp.coeFn_toLp _
    have hv (i : Fin d) (a : ι) : MemWkp k p (V i a) Ω :=
      (MemWkp_congr_ae hp hΩ (he i a)).mpr ((hu a).chosenWeakPartial_mem i)
    have hd (i : Fin d) (a : ι) :
        iteratedWeakSobolevNorm k p (V i a) Ω ≤ ENNReal.ofReal (B a) := by
      rw [wkpNorm_congr_ae hp hΩ (he i a)]
      exact (wkpNorm_chosenWeakPartial_le_wkpNorm_succ k (U a) i).trans (hb a)
    have hV (i : Fin d) : Summable (V i) := by
      apply Summable.of_norm
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => ?_) hB.abs
      have h0 := (wkpNorm_mono_order (p := p) (Nat.zero_le k) (V i a) Ω).trans (hd i a)
      rw [wkpNorm_zero] at h0
      rw [Lp.norm_def]
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (h0.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
    refine memWkp_succ_of_hasWeakPartialDeriv hp hΩ (Lp.memLp u)
      (fun i => ih (hV i).hasSum (hv i) (hd i)) fun i => ?_
    refine hasWeakPartialDeriv_of_hasSum_Lp i hs (hV i).hasSum fun a => ?_
    exact (chosenWeakPartialOrZero_isWeakPartial_of_mem (hu a).memW1p i).congr_ae
      .rfl (he i a).symm

end ClosedGraph

omit [NeZero d] in
theorem MemWkp_of_iter_tendsto_eLpNorm
    {p : ℝ≥0∞} (hp_one : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (k : ℕ)
    {u_n : ℕ → E → ℝ}
    (hu_n_mem : ∀ n, MemWkp (d := d) k p (u_n n) Ω)
    (v : ∀ j : ℕ, (Fin j → Fin d) → E → ℝ)
    (hv_lp : ∀ (j : ℕ) (β : Fin j → Fin d), j ≤ k →
      MemLp (v j β) p (volume.restrict Ω))
    (h_iter_tendsto : ∀ (j : ℕ) (β : Fin j → Fin d), j ≤ k →
      Tendsto
        (fun n => eLpNorm
          (fun x => iterWeakPartial (d := d) p j β (u_n n) Ω x - v j β x)
          p (volume.restrict Ω))
        atTop (𝓝 0)) :
    MemWkp (d := d) k p (v 0 ![]) Ω ∧
      ∀ (j : ℕ) (β : Fin j → Fin d), j ≤ k →
        iterWeakPartial (d := d) p j β (v 0 ![]) Ω =ᵐ[volume.restrict Ω] v j β := by
  classical
  induction k generalizing u_n v with
  | zero =>
    exact ⟨hv_lp 0 ![] le_rfl, fun j β hj => by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rw [Subsingleton.elim β (![] : Fin 0 → Fin d)]
      rfl⟩
  | succ k ih =>
    let D (i : Fin d) (n : ℕ) := chosenWeakPartialOrZero p i (u_n n) Ω
    let V (i : Fin d) (j : ℕ) (β : Fin j → Fin d) := v (j + 1) (Fin.cons i β)
    have hd (i : Fin d) (n : ℕ) : MemWkp k p (D i n) Ω := (hu_n_mem n).chosenWeakPartial_mem i
    have hV (i : Fin d) (j : ℕ) (β : Fin j → Fin d) (hj : j ≤ k) :=
      hv_lp (j + 1) (Fin.cons i β) (Nat.succ_le_succ hj)
    have ht (i : Fin d) (j : ℕ) (β : Fin j → Fin d) (hj : j ≤ k) :
        Tendsto (fun n => eLpNorm (fun x => iterWeakPartial p j β (D i n) Ω x - V i j β x)
          p (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa only [iterWeakPartial_succ, Fin.cons_zero, Fin.cons_succ, D, V] using
        h_iter_tendsto (j + 1) (Fin.cons i β) (Nat.succ_le_succ hj)
    have hlim i := ih (hd i) (V i) (hV i) (ht i)
    have hw (i : Fin d) : DeGiorgi.HasWeakPartialDeriv i (V i 0 ![]) (v 0 ![]) Ω :=
      hasWeakPartialDeriv_of_tendsto_eLpNorm hp_one i (fun n => (hu_n_mem n).memLp)
        (fun n => (hd i n).memLp) (hv_lp 0 ![] (Nat.zero_le _)) (hlim i).1.memLp
        (fun n => chosenWeakPartialOrZero_isWeakPartial_of_mem (hu_n_mem n).memW1p i)
        (h_iter_tendsto 0 ![] (Nat.zero_le _)) (ht i 0 ![] (Nat.zero_le _))
    have h := memWkp_succ_of_hasWeakPartialDeriv hp_one hΩ (hv_lp 0 ![] (Nat.zero_le _))
      (fun i => (hlim i).1) hw
    refine ⟨h, ?_⟩
    rintro (_ | j) β hj
    · rw [Subsingleton.elim β (![] : Fin 0 → Fin d)]
      rfl
    · have he := h.chosenWeakPartial_ae_eq hp_one hΩ
        ((hlim (β 0)).1.memLp.locallyIntegrable hp_one) (hw (β 0))
      rw [iterWeakPartial_succ]
      refine (iterWeakPartial_ae_congr hp_one hΩ j (Fin.tail β) he).trans ?_
      simpa only [V, Fin.cons_self_tail] using
        (hlim (β 0)).2 j (Fin.tail β) (Nat.le_of_succ_le_succ hj)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
