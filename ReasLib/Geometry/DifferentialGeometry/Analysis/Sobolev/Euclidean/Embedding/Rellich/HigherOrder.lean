/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Higher-order compactness via iterated weak partials

For smooth functions of compact support the weak and classical iterated
partials agree. This identification lets us use the exact Sobolev norm
decomposition at each order before extracting a common subsequence.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section Directions

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {u : V → ℝ} {j : ℕ}

theorem fderiv_iteratedFDeriv_apply_const
    (hu : ContDiff ℝ ∞ u) (v : Fin j → V) (w : V) :
    (fun x => fderiv ℝ (fun y => iteratedFDeriv ℝ j u y v) x w) =
      fun x => iteratedFDeriv ℝ (j + 1) u x (Fin.cons w v) := by
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℝ v
  have hd : Differentiable ℝ (iteratedFDeriv ℝ j u) :=
    (hu.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp)
  funext x
  exact congrArg (fun L : V →L[ℝ] ℝ => L w) (A.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv

private theorem mixed_of_smooth (hu : ContDiff ℝ ∞ u) (a b x : V) :
    fderiv ℝ (fun y => fderiv ℝ u y b) x a =
      fderiv ℝ (fun y => fderiv ℝ u y a) x b := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (v w : V) : fderiv ℝ (fun y => fderiv ℝ u y w) x v =
      fderiv ℝ (fderiv ℝ u) x v w :=
    congrArg (fun L : V →L[ℝ] ℝ => L v)
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [he, he]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) a b

/-- A fixed directional derivative commutes past any number of derivatives.
Only the ordinary symmetry of the second derivative is needed. -/
theorem iteratedFDeriv_fderiv_cons_eq
    (hu : ContDiff ℝ ∞ u) (v : Fin j → V) (b : V) :
    (fun x => iteratedFDeriv ℝ j (fun y => fderiv ℝ u y b) x v) =
      fun x => iteratedFDeriv ℝ (j + 1) u x (Fin.cons b v) := by
  induction j with
  | zero =>
    funext x
    simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    obtain ⟨⟨a, v⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (j + 1) => V)).surjective v
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    have hw : ContDiff ℝ ∞ (fun y => fderiv ℝ u y b) :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hf : ContDiff ℝ ∞ (fun y => iteratedFDeriv ℝ j u y v) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => V) ℝ v).contDiff.comp
        (hu.iteratedFDeriv_right (by simp))
    rw [← fderiv_iteratedFDeriv_apply_const hw, ih, ← fderiv_iteratedFDeriv_apply_const hu,
      ← fderiv_iteratedFDeriv_apply_const hu, ← fderiv_iteratedFDeriv_apply_const hu]
    exact funext (mixed_of_smooth hf a b)

end Directions

theorem iterWeakPartial_ae_eq_iteratedFDeriv_of_smooth
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (j : ℕ) (α : Fin j → Fin d) :
    iterWeakPartial p j α u Ω =ᵐ[volume.restrict Ω]
      (fun x => iteratedFDeriv ℝ j u x (fun i => EuclideanSpace.single (α i) 1)) := by
  induction j generalizing u with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    rw [iterWeakPartial_succ]
    have h := chosenWeakPartial_smooth_compact_ae_eq hp hΩ hu hc (α 0)
    refine (iterWeakPartial_ae_congr hp hΩ _ _ h).trans ?_
    refine (ih ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      (hc.fderiv_apply (𝕜 := ℝ) _) _).trans ?_
    rw [iteratedFDeriv_fderiv_cons_eq hu]
    filter_upwards with x
    apply congrArg (iteratedFDeriv ℝ (j + 1) u x)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

/-- The first-order Sobolev norm of a smooth scalar field splits into
its function norm and the sum of its classical derivative norms. -/
theorem wkpNorm_one_of_smooth {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    iteratedWeakSobolevNorm 1 p u Ω = eLpNorm u p (volume.restrict Ω) +
      ∑ i : Fin d, eLpNorm (fun x => fderiv ℝ u x (EuclideanSpace.single i 1))
        p (volume.restrict Ω) := by
  exact wkpNorm_one_of_witness hp hΩ
    ((DeGiorgi.MemW1pWitness.ofContDiffHasCompactSupport hu hc).restrict hΩ (Set.subset_univ _))

/-- A single subsequence converges for every weak partial of order at most
`k`. Each such derivative has its full first-order norm bounded by the original
order-`k+1` bound, with no dimension factor. -/
theorem rellich_kondrachov_Wkp_seq_smooth
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {k : ℕ} {u : ℕ → E → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hc : ∀ n, HasCompactSupport (u n)) (hs : ∀ n, tsupport (u n) ⊆ Ω)
    {R : ℝ} (hR : ∀ n, iteratedWeakSobolevNorm (k + 1) p (u n) Ω ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (j : ℕ), j ≤ k → ∀ α : Fin j → Fin d,
        ∃ w : E → ℝ, MemLp w p (volume.restrict Ω) ∧
          Tendsto (fun n => eLpNorm (iterWeakPartial p j α (u (φ n)) Ω - w)
            p (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let I := Σ j : Fin (k + 1), Fin j.1 → Fin d
  let V (t : I) (i : Fin t.1.1) : E := EuclideanSpace.single (t.2 i) 1
  let s (t : I) (n : ℕ) (x : E) := iteratedFDeriv ℝ t.1.1 (u n) x (V t)
  have hsm (t : I) (n : ℕ) : ContDiff ℝ ∞ (s t n) :=
    (ContinuousMultilinearMap.apply ℝ _ ℝ (V t)).contDiff.comp
      ((hu n).iteratedFDeriv_right (by simp))
  have hsub (t : I) (n : ℕ) : tsupport (s t n) ⊆ tsupport (u n) := by
    refine Set.Subset.trans ?_ (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (n := t.1.1))
    apply closure_mono
    intro x hx he
    exact hx (by simp [s, show iteratedFDeriv ℝ t.1.1 (u n) x = 0 from he])
  have hc' (t : I) (n : ℕ) : HasCompactSupport (s t n) :=
    (hc n).of_isClosed_subset (isClosed_tsupport _) (hsub t n)
  have hae (t : I) (n : ℕ) :
      iterWeakPartial p t.1.1 t.2 (u n) Ω =ᵐ[volume.restrict Ω] s t n :=
    iterWeakPartial_ae_eq_iteratedFDeriv_of_smooth hp hΩ (hu n) (hc n) _ _
  have hbound (t : I) (n : ℕ) :
      eLpNorm (s t n) p (volume.restrict Ω) +
        (∑ i : Fin d, eLpNorm (fun x => fderiv ℝ (s t n) x (EuclideanSpace.single i 1))
          p (volume.restrict Ω)) ≤ ENNReal.ofReal R := by
    rw [← wkpNorm_one_of_smooth hp hΩ (hsm t n) (hc' t n), ← wkpNorm_congr_ae hp hΩ (hae t n)]
    exact (wkpNorm_iterWeakPartial_le 1 (u n) t.2).trans
      ((wkpNorm_mono_order (by have := t.1.2; omega) _ _).trans (hR n))
  obtain ⟨φ, a, hφ, ha, ht⟩ :=
    exists_diagonal_extraction_lp (μ := fun _ => volume.restrict Ω) (p := p) (s := s) (by
      intro t ψ _
      exact rellich_kondrachov_W01p_seq_smooth hΩ hb hp hp_top
        (u := fun n => s t (ψ n)) (R := R) (fun n => hsm t (ψ n)) (fun n => hc' t (ψ n))
        (fun n => (hsub t (ψ n)).trans (hs _))
        (fun n => le_add_right le_rfl |>.trans (hbound t (ψ n)))
        (fun n => le_add_left le_rfl |>.trans (hbound t (ψ n))))
  refine ⟨φ, hφ, fun j hj α => ?_⟩
  let t : I := ⟨⟨j, Nat.lt_succ_of_le hj⟩, α⟩
  refine ⟨a t, ha t, (Filter.tendsto_congr (fun n => ?_)).mpr (ht t)⟩
  exact eLpNorm_congr_ae ((hae t (φ n)).sub EventuallyEq.rfl)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
