/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ProductDifferenceBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Multiply
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Flux

noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

def coefficientDerivativeField (p : ℝ≥0∞) (a : E → Matrix (Fin d) (Fin d) ℝ)
    (u : E → ℝ) (Omega : Set E) (l : Fin d) : E → E :=
  fun x => WithLp.toLp 2 fun i => ∑ j : Fin d,
    (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1) *
      chosenWeakPartialOrZero p j u Omega x

def coefficientDerivativeSource (p : ℝ≥0∞) (a : E → Matrix (Fin d) (Fin d) ℝ)
    (u : E → ℝ) (Omega : Set E) (l : Fin d) : E → ℝ :=
  weakFlux p Omega (fun j i x => fderiv ℝ (fun y => a y i j) x (EuclideanSpace.single l 1))
    (fun j => chosenWeakPartialOrZero p j u Omega)

theorem locallyIntegrable_coefficientDerivativeField_apply
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E}
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
    {u : E → ℝ} (hu : MemW1p p u Omega) (l i : Fin d) :
    LocallyIntegrable (fun x => coefficientDerivativeField p a u Omega l x i)
      (volume.restrict Omega) :=
  locallyIntegrable_finsetSum Finset.univ (fun j _ =>
    ((chosenWeakPartialOrZero_memLp_of_mem hu j).locallyIntegrable hp).continuous_mul
      (((ha i j).continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem locallyIntegrable_coefficientDerivativeSource
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E}
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ 2 (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    LocallyIntegrable (coefficientDerivativeSource p a u Omega l) (volume.restrict Omega) := by
  unfold coefficientDerivativeSource weakFlux fluxTerm
  apply locallyIntegrable_finsetSum Finset.univ
  intro j _
  apply locallyIntegrable_finsetSum Finset.univ
  intro i _
  have hw : MemW1p p (chosenWeakPartialOrZero p j u Omega) Omega :=
    MemWkp.one_iff_memW1p.mp (hu.chosenWeakPartial_mem j)
  have hda : ContDiff ℝ 1
      (fun x => (fderiv ℝ (fun y => a y i j) x) (EuclideanSpace.single l 1)) :=
    ((ha i j).fderiv_right (by norm_num)).clm_apply contDiff_const
  exact (((chosenWeakPartialOrZero_memLp_of_mem hw i).locallyIntegrable hp).continuous_mul
      hda.continuous).add
    (((chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j).locallyIntegrable hp).continuous_mul
      ((hda.continuous_fderiv one_ne_zero).clm_apply continuous_const))

private theorem memLp_continuous_mul
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a f : E → ℝ} (ha : Continuous a)
    (hf : MemLp f p (volume.restrict Omega)) :
    MemLp (fun x => a x * f x) p (volume.restrict Omega) :=
  hf.continuousOn_mul_of_ae_zero_off ha.continuousOn hcompact hcompact.measurableSet
    ((ae_restrict_mem hOmega).mono fun _ hx hn => (hn (subset_closure hx)).elim)

theorem memLp_coefficientDerivativeField
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemW1p p u Omega) (l : Fin d) :
    MemLp (coefficientDerivativeField p a u Omega l) p (volume.restrict Omega) := by
  refine MemLp.of_eval_piLp ?_
  intro i
  simpa only [coefficientDerivativeField, PiLp.toLp_apply] using
    memLp_finsetSum Finset.univ (fun j _ =>
      memLp_continuous_mul hOmega hcompact (contDiff_partial_eta (ha i j) l).continuous
        (chosenWeakPartialOrZero_memLp_of_mem hu j))

theorem memLp_coefficientDerivativeSource
    {Omega : Set E} (hOmega : MeasurableSet Omega)
    (hcompact : IsCompact (closure Omega))
    {p : ℝ≥0∞} {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    MemLp (coefficientDerivativeSource p a u Omega l) p (volume.restrict Omega) := by
  unfold coefficientDerivativeSource weakFlux fluxTerm
  apply memLp_finsetSum Finset.univ
  intro j _
  apply memLp_finsetSum Finset.univ
  intro i _
  have hdu : MemW1p p (chosenWeakPartialOrZero p j u Omega) Omega :=
    (MemWkp.one_iff_memW1p).mp (hu.chosenWeakPartial_mem j)
  exact (memLp_continuous_mul hOmega hcompact (contDiff_partial_eta (ha i j) l).continuous
      (chosenWeakPartialOrZero_memLp_of_mem hdu i)).add
    (memLp_continuous_mul hOmega hcompact
      (contDiff_partial_eta (contDiff_partial_eta (ha i j) l) i).continuous
      (chosenWeakPartialOrZero_memLp_of_mem hu.memW1p j))

private theorem memWkp_smooth_mul
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    (hcompact : IsCompact (closure Omega))
    {a f : E → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hf : MemWkp m p f Omega) :
    MemWkp m p (fun x => a x * f x) Omega := by
  obtain ⟨C, _, hC⟩ :=
    DifferentialGeometry.Analysis.Calculus.exists_uniform_iteratedFDerivWithin_bound_of_contDiffOn
      isOpen_univ ha.contDiffOn hcompact (subset_univ _) m
  exact MemWkp.smul_smooth_bounded m hp hOmega ha
    (fun j hj x hx => by
      simpa only [iteratedFDerivWithin_univ] using hC x (subset_closure hx) j hj) hf

theorem memWkp_coefficientDerivativeSource
    (m : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    (hcompact : IsCompact (closure Omega))
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp (m + 2) p u Omega) (l : Fin d) :
    MemWkp m p (coefficientDerivativeSource p a u Omega l) Omega := by
  unfold coefficientDerivativeSource weakFlux fluxTerm
  apply MemWkp.finset_sum hp hOmega Finset.univ
  intro j _
  apply MemWkp.finset_sum hp hOmega Finset.univ
  intro i _
  exact MemWkp.add hp hOmega
    (memWkp_smooth_mul m hp hOmega hcompact (contDiff_partial_eta (ha i j) l)
      ((hu.chosenWeakPartial_mem j).chosenWeakPartial_mem i))
    (memWkp_smooth_mul m hp hOmega hcompact
      (contDiff_partial_eta (contDiff_partial_eta (ha i j) l) i)
      ((hu.chosenWeakPartial_mem j).le_of_le (Nat.le_succ m)))

theorem hasWeakDiv_coefficientDerivativeField
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Omega : Set E} (hOmega : IsOpen Omega)
    {a : E → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => a x i j))
    {u : E → ℝ} (hu : MemWkp 2 p u Omega) (l : Fin d) :
    HasWeakDiv (coefficientDerivativeSource p a u Omega l)
      (coefficientDerivativeField p a u Omega l) Omega := by
  intro φ hd hc hs
  have h := integral_fluxPairing hp hOmega
    (fun j i => (contDiff_partial_eta (ha i j) l).contDiffOn)
    (fun j => (hu.chosenWeakPartial_mem j).memW1p) hd hc hs
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with x
  simp only [coefficientDerivativeField, PiLp.toLp_apply, Finset.sum_mul, fluxPairing]
  exact Finset.sum_comm

end DeGiorgi
