/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.WeakPartial
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroExtension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.HigherOrderBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Estimates.WeightedSums


noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
/-- Lift a uniform derivative estimate from order j to order k.
Every lower-order term and every direction contributes exactly once. -/
theorem wkpNorm_le_of_iterWeakPartial_estimate
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ} (m j k : ℕ)
    {C A : ℝ} {R : ℝ≥0∞} (D : (Fin m → Fin d) → ℝ)
    (hA : 0 ≤ A) (hD : ∀ α, 0 ≤ D α)
    (hbase : iteratedWeakSobolevNorm (m + j) p u Ω ≤ ENNReal.ofReal A * R)
    (hstep : ∀ α : Fin m → Fin d, iteratedWeakSobolevNorm k p (iterWeakPartial p m α u Ω) Ω ≤
      ENNReal.ofReal C * (iteratedWeakSobolevNorm j p (iterWeakPartial p m α u Ω) Ω +
        ENNReal.ofReal (D α) * R)) :
    iteratedWeakSobolevNorm (m + k) p u Ω ≤
      ENNReal.ofReal (max 1 C * (A + ∑ α, D α)) * R := by
  classical
  rw [Nat.add_comm, wkpNorm_add_eq]
  rw [Nat.add_comm, wkpNorm_add_eq] at hbase
  have hsum : 0 ≤ ∑ α, D α := Finset.sum_nonneg fun α _ => hD α
  have hc : 1 ≤ ENNReal.ofReal (max 1 C) := by
    exact ENNReal.one_le_ofReal.mpr (le_max_left ..)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hA hsum, mul_assoc, add_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left hbase _) zero_le)
  rw [add_assoc, mul_add]
  refine add_le_add (le_mul_of_one_le_left' hc) ?_
  refine (Finset.sum_le_sum fun α _ => hstep α).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← ENNReal.ofReal_sum_of_nonneg (fun α _ => hD α)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right ..)) zero_le

omit [NeZero d] in
theorem wkpNorm_succ_le_wkpNorm_add_sum_partial
    (k : ℕ) (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) :
    iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω ≤
      iteratedWeakSobolevNorm (d := d) k p u Ω +
      ∑ i : Fin d,
        iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω := by
  classical
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω u]
  refine add_le_add ?_ (le_refl _)
  have h0 : iteratedWeakSobolevNorm (d := d) 0 p u Ω ≤ iteratedWeakSobolevNorm (d := d) k p u Ω :=
    wkpNorm_mono_order (d := d) (Nat.zero_le k) u Ω
  rwa [wkpNorm_zero (d := d) p u Ω] at h0

omit [NeZero d] in
theorem eLpNorm_le_wkpNorm
    (k : ℕ) (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) :
    eLpNorm u p (volume.restrict Ω) ≤ iteratedWeakSobolevNorm (d := d) k p u Ω := by
  have h0 : iteratedWeakSobolevNorm (d := d) 0 p u Ω ≤ iteratedWeakSobolevNorm (d := d) k p u Ω :=
    wkpNorm_mono_order (d := d) (Nat.zero_le k) u Ω
  rwa [wkpNorm_zero (d := d) p u Ω] at h0

omit [NeZero d] in
theorem wkpNorm_chosenWeakPartial_le
    (k : ℕ) {p : ℝ≥0∞} {Ω : Set E} (u : E → ℝ) (i : Fin d) :
    iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω ≤
      iteratedWeakSobolevNorm (d := d) (k + 1) p u Ω :=
  wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) k u i

omit [NeZero d] in
theorem MemWkp.mem_and_norm_le_of_hasWeakPartialDeriv
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hu : MemWkp (k + 1) p u Ω)
    {i : Fin d} (hg : LocallyIntegrable g (volume.restrict Ω))
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω) :
    MemWkp k p g Ω ∧ iteratedWeakSobolevNorm k p g Ω ≤ iteratedWeakSobolevNorm (k + 1) p u Ω := by
  have heq := hu.chosenWeakPartial_ae_eq hp hΩ hg hweak
  refine ⟨(MemWkp_congr_ae hp hΩ heq).mp (hu.chosenWeakPartial_mem i), ?_⟩
  rw [← wkpNorm_congr_ae hp hΩ heq]
  exact wkpNorm_chosenWeakPartial_le k u i

omit [NeZero d] in
theorem MemWkp.const_smul_of_ae_eq
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u f : E → ℝ} (hu : MemWkp k p u Ω) (c : ℝ)
    (hf : f =ᵐ[volume.restrict Ω] fun x => c * u x) :
    MemWkp k p f Ω ∧ iteratedWeakSobolevNorm k p f Ω =
      ENNReal.ofReal ‖c‖ * iteratedWeakSobolevNorm k p u Ω := by
  refine ⟨(MemWkp_congr_ae hp hΩ hf).mpr (hu.const_smul hp hΩ c), ?_⟩
  rw [wkpNorm_congr_ae hp hΩ hf, wkpNorm_const_smul hp hΩ hu c, ofReal_norm]

omit [NeZero d] in
theorem MemWkp.finset_sum
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, MemWkp (d := d) k p (f i) Ω) :
    MemWkp (d := d) k p (fun x => ∑ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      simpa using MemWkp_zero_fun (d := d) hp hΩ
  | insert a t ha iht =>
      have h_split : (fun x => ∑ i ∈ insert a t, f i x) =
          (fun x => f a x + ∑ i ∈ t, f i x) := by
        funext x; rw [Finset.sum_insert ha]
      rw [h_split]
      refine MemWkp.add (d := d) hp hΩ (hf a (Finset.mem_insert_self a t)) ?_
      exact iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [NeZero d] in
theorem wkpNorm_sum_le
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, MemWkp (d := d) k p (f i) Ω) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ i ∈ s, f i x) Ω ≤
      ∑ i ∈ s, iteratedWeakSobolevNorm (d := d) k p (f i) Ω := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      rw [wkpNorm_zero_fun_zero (d := d) hp hΩ]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h_split : (fun x => ∑ i ∈ insert a s, f i x) =
          (fun x => f a x + ∑ i ∈ s, f i x) := by
        funext x
        rw [Finset.sum_insert ha]
      rw [h_split]
      have ha_mem : MemWkp (d := d) k p (f a) Ω :=
        hf a (Finset.mem_insert_self a s)
      have hs_mem : ∀ i ∈ s, MemWkp (d := d) k p (f i) Ω :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h_sum_mem : MemWkp (d := d) k p (fun x => ∑ i ∈ s, f i x) Ω :=
        MemWkp.finset_sum (d := d) hp hΩ s f hs_mem
      have h_triangle :=
        wkpNorm_add_le (d := d) hp hΩ ha_mem h_sum_mem
      exact h_triangle.trans (add_le_add (le_refl _) (ih hs_mem))

omit [NeZero d] in
theorem wkpNorm_sub_le
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : MemWkp (d := d) k p u Ω)
    (hv : MemWkp (d := d) k p v Ω) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => u x - v x) Ω ≤
      iteratedWeakSobolevNorm (d := d) k p u Ω +
        iteratedWeakSobolevNorm (d := d) k p v Ω := by
  classical
  have hv_neg : MemWkp (d := d) k p (fun x => -v x) Ω :=
    MemWkp.neg (d := d) hp hΩ hv
  calc
    iteratedWeakSobolevNorm (d := d) k p (fun x => u x - v x) Ω =
        iteratedWeakSobolevNorm (d := d) k p (fun x => u x + -v x) Ω := by rfl
    _ ≤ iteratedWeakSobolevNorm (d := d) k p u Ω +
        iteratedWeakSobolevNorm (d := d) k p (fun x => -v x) Ω :=
      wkpNorm_add_le (d := d) hp hΩ hu hv_neg
    _ = iteratedWeakSobolevNorm (d := d) k p u Ω +
        iteratedWeakSobolevNorm (d := d) k p v Ω := by
      rw [show (fun x => -v x) = fun x => (-1 : ℝ) * v x by
        funext x
        ring]
      rw [wkpNorm_const_smul (d := d) hp hΩ hv (-1)]
      simp

omit [NeZero d] in
theorem wkpNorm_sum_le_of_bounds
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} (S : Finset ι) (F : ι → E → ℝ)
    (hF : ∀ a ∈ S, MemWkp (d := d) k p (F a) Ω)
    (κ : ι → ℝ) (hκ_nn : ∀ a ∈ S, 0 ≤ κ a) (D : ℝ≥0∞)
    (hbound : ∀ a ∈ S,
      iteratedWeakSobolevNorm (d := d) k p (F a) Ω ≤ ENNReal.ofReal (κ a) * D) :
    iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ a ∈ S, F a x) Ω ≤
      ENNReal.ofReal (∑ a ∈ S, κ a) * D := by
  exact (wkpNorm_sum_le hp hΩ S F hF).trans
    (Estimates.sum_le_of_le_ofReal_mul S (fun a => iteratedWeakSobolevNorm k p (F a) Ω)
      κ D hκ_nn hbound)

omit [NeZero d] in
theorem wkpNorm_sum_le_of_le_ofReal_mul
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι : Type*} [Fintype ι] (f : ι → E → ℝ) (A : ℝ≥0∞)
    (hf : ∀ i, MemWkp (d := d) k p (f i) Ω)
    (hbound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := d) k p (f i) Ω ≤ ENNReal.ofReal C * A) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ i, f i x) Ω ≤
        ENNReal.ofReal C * A := by
  classical
  choose C hC hbound using hbound
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  exact wkpNorm_sum_le_of_bounds hp hΩ Finset.univ f (fun i _ => hf i) C (fun i _ => hC i)
    A (fun i _ => hbound i)

omit [NeZero d] in
theorem wkpNorm_sum_le_of_le_ofReal_mul_uniform
    {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {ι δ : Type*} [Fintype ι] (f : ι → δ → E → ℝ) (A : δ → ℝ≥0∞)
    (hf : ∀ i a, MemWkp (d := d) k p (f i a) Ω)
    (hbound : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ a,
      iteratedWeakSobolevNorm (d := d) k p (f i a) Ω ≤
        ENNReal.ofReal C * A a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a,
      iteratedWeakSobolevNorm (d := d) k p (fun x => ∑ i, f i a x) Ω ≤
        ENNReal.ofReal C * A a := by
  classical
  choose C hC hbound using hbound
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun a => ?_⟩
  exact wkpNorm_sum_le_of_bounds hp hΩ Finset.univ (fun i => f i a) (fun i _ => hf i a) C
    (fun i _ => hC i) (A a) (fun i _ => hbound i a)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
