/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

/-!
# Graph flattening and the Piola transform

A signed shear flattens a graph over a real Euclidean space. The associated Piola
transform has pointwise regularity and preserves divergence for either sign.
-/

public section

noncomputable section

open scoped BigOperators

namespace VariationalRegularization
namespace GraphFlattening

/-- The signed graph shear leaves the horizontal coordinate fixed and sends the vertical
coordinate to the graph height plus `σ` times that coordinate. -/
@[expose] def chart {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) := (q.1, ψ q.1 + σ * q.2)

/-- The Piola transform in product coordinates evaluates `G` at the signed graph shear,
keeps its horizontal component, and multiplies the vertical component minus the graph
derivative applied to the horizontal component by `σ`. -/
@[expose] def field {n : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ)
    (G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ)
    (q : EuclideanSpace ℝ (Fin n) × ℝ) :=
  let v := G (chart ψ σ q)
  (v.1, σ * (v.2 - fderiv ℝ ψ q.1 v.1))

/-- If the graph is `C²` at the horizontal coordinate of `q` and `G` is `C¹` at its chart
image, the Piola field is `C¹` at `q`. -/
lemma contDiffAt_field {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ q.1) (hG : ContDiffAt ℝ 1 G (chart ψ σ q)) :
    ContDiffAt ℝ 1 (field ψ σ G) q := by
  have hchart : ContDiffAt ℝ 1 (chart ψ σ) q :=
    contDiffAt_fst.prodMk (((hψ.of_le (m := 1) (by norm_num)).comp q contDiffAt_fst).add
      (contDiffAt_const.mul contDiffAt_snd))
  have hcomp := hG.comp q hchart
  have hB := (hψ.fderiv_right (m := 1) (by norm_num)).comp q contDiffAt_fst
  exact hcomp.fst.prodMk (contDiffAt_const.mul (hcomp.snd.sub (hB.clm_apply hcomp.fst)))

/-- For a graph that is `C²` at the horizontal coordinate of `q`, a sign satisfying
`σ * σ = 1`, and a field differentiable at the chart image of `q`, the divergence of the
Piola field at `q` equals the divergence of the original field at that image. -/
lemma divergence_eq {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ}
    {q : EuclideanSpace ℝ (Fin n) × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ q.1) (hσ : σ * σ = 1)
    (hG : DifferentiableAt ℝ G (chart ψ σ q)) :
    (∑ j : Fin n, (fderiv ℝ (field ψ σ G) q (EuclideanSpace.single j 1, 0)).1 j) +
        (fderiv ℝ (field ψ σ G) q (0, 1)).2 =
      (∑ j : Fin n, (fderiv ℝ G (chart ψ σ q) (EuclideanSpace.single j 1, 0)).1 j) +
        (fderiv ℝ G (chart ψ σ q) (0, 1)).2 := by
  let A := fderiv ℝ G (chart ψ σ q)
  let B := fderiv ℝ ψ q.1
  let C := fderiv ℝ (fderiv ℝ ψ) q.1
  let L : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (B.comp (ContinuousLinearMap.fst ℝ _ _) + σ • ContinuousLinearMap.snd ℝ _ _)
  have hchart : HasFDerivAt (chart ψ σ) L q := by
    exact hasFDerivAt_fst.prodMk
      (((hψ.differentiableAt (by norm_num)).hasFDerivAt.comp q hasFDerivAt_fst).add
        (hasFDerivAt_snd.const_mul σ))
  have hcomp := hG.hasFDerivAt.comp q hchart
  have hB : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ fderiv ℝ ψ p.1)
      (C.comp (ContinuousLinearMap.fst ℝ _ _)) q :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt.comp q hasFDerivAt_fst
  have hF := hcomp.fst.prodMk ((hcomp.snd.sub (hB.clm_apply hcomp.fst)).const_mul σ)
  have hfd := hF.fderiv
  change fderiv ℝ (field ψ σ G) q = _ at hfd
  rw [hfd]
  have hsum : B ((A (0, 1)).1) =
      ∑ j : Fin n, (A (0, 1)).1 j * B (EuclideanSpace.single j 1) := by
    simpa only [smul_eq_mul] using
      ContinuousLinearMap.apply_eq_sum_euclideanBasis B (A (0, 1)).1
  change (∑ j : Fin n, (A (L (EuclideanSpace.single j 1, 0))).1 j) +
      σ * ((A (L (0, 1))).2 -
        (B (A (L (0, 1))).1 + C 0 (G (chart ψ σ q)).1)) = _
  simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, map_zero, zero_apply, add_zero, smul_eq_mul]
  change (∑ j : Fin n, (A (EuclideanSpace.single j 1,
      B (EuclideanSpace.single j 1) + σ * 0)).1 j) +
      σ * ((A (0, B 0 + σ * 1)).2 - B (A (0, B 0 + σ * 1)).1) = _
  simp only [map_zero, mul_zero, add_zero, zero_add, mul_one]
  have hA (j : Fin n) : A (EuclideanSpace.single j 1, B (EuclideanSpace.single j 1)) =
      A (EuclideanSpace.single j 1, 0) + B (EuclideanSpace.single j 1) • A (0, 1) := by
    rw [← map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  simp only [hA, Prod.fst_add, PiLp.add_apply]
  rw [Finset.sum_add_distrib]
  have hvert : A (0, σ) = σ • A (0, 1) := by
    rw [← map_smul]
    congr 1
    apply Prod.ext <;> simp
  rw [hvert]
  change (∑ j : Fin n, (A (EuclideanSpace.single j 1, 0)).1 j) +
      (∑ j : Fin n, B (EuclideanSpace.single j 1) * (A (0, 1)).1 j) +
      σ * (σ * (A (0, 1)).2 - B (σ • (A (0, 1)).1)) =
      (∑ j : Fin n, (A (EuclideanSpace.single j 1, 0)).1 j) + (A (0, 1)).2
  rw [map_smul, smul_eq_mul, hsum]
  have hcancel : (∑ j : Fin n, B (EuclideanSpace.single j 1) * (A (0, 1)).1 j) =
      ∑ j : Fin n, (A (0, 1)).1 j * B (EuclideanSpace.single j 1) := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  rw [hcancel]
  rw [mul_sub, ← mul_assoc σ σ _, ← mul_assoc σ σ _, hσ]
  ring

/-- The pure signed graph shear on product coordinates is injective. -/
lemma chart_injective
    {n : ℕ}
    {σ : ℝ}
    (hσ_cases : σ = 1 ∨ σ = -1)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Function.Injective (chart ψ σ) := by
  intro q r hqr
  change (q.1, ψ q.1 + σ * q.2) = (r.1, ψ r.1 + σ * r.2) at hqr
  have hpair_inj : q.1 = r.1 ∧ ψ q.1 + σ * q.2 = ψ r.1 + σ * r.2 := by
    exact Prod.mk.inj hqr
  have hfst : q.1 = r.1 := hpair_inj.1
  have hsnd : ψ q.1 + σ * q.2 = ψ r.1 + σ * r.2 := hpair_inj.2
  have hsecond : q.2 = r.2 := by
    -- Once the base coordinates agree, the sign normalization cancels the vertical shear.
    have hsnd' : σ * q.2 = σ * r.2 := by
      simpa [hfst] using hsnd
    rcases hσ_cases with hσ | hσ
    · subst σ
      simpa using hsnd'
    · subst σ
      simpa using hsnd'
  exact Prod.ext hfst hsecond

end GraphFlattening
end VariationalRegularization
