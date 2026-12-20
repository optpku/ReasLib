/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lipschitz Hessians and gradient remainders

`HasLipschitzContinuousHessian` requires twice continuous differentiability and a
global Lipschitz bound on the second Fréchet derivative. On real Hilbert spaces,
the bound transfers to the Hessian operator and gives two-sided Loewner bounds
on the change in the Hessian.

`HessianLipschitzOn` gives the corresponding hypothesis on an open convex set.
Integrating the Hessian along a segment bounds the first-order Taylor remainder
of the gradient by `(L / 2) * ‖y - x‖²`, where `L` is the Hessian Lipschitz constant.
-/

public section

noncomputable section

universe u

open scoped Gradient InnerProduct

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-valued function has Lipschitz-continuous Hessian with constant `L₃`
when it is twice continuously differentiable and its second Fréchet derivative
`x ↦ fderiv ℝ (fderiv ℝ f) x` is globally `L₃`-Lipschitz in operator norm. On real Hilbert
spaces, the usual Hessian-operator surface is recovered by the derived theorem
`HasLipschitzContinuousHessian.lipschitz`. -/
class HasLipschitzContinuousHessian (L3 : NNReal) (f : E → ℝ) : Prop where
  /-- The function is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 f
  /-- The second Fréchet derivative is globally `L₃`-Lipschitz in operator norm. -/
  sndFDeriv_lipschitz : LipschitzWith L3 (fun x ↦ fderiv ℝ (fderiv ℝ f) x)

/-- The set of twice continuously differentiable functions whose second Fréchet derivative
is globally Lipschitz with constant `M`. -/
notation "C22[" M "]" => _root_.Set.ofPred (HasLipschitzContinuousHessian M)

/-- Global twice continuous differentiability and a global Lipschitz bound on the second Fréchet
derivative give a Lipschitz-continuous Hessian. -/
instance HasLipschitzContinuousHessian.ofFacts {L3 : NNReal} {f : E → ℝ}
    [Fact (ContDiff ℝ 2 f)]
    [Fact (LipschitzWith L3 (fun x ↦ fderiv ℝ (fderiv ℝ f) x))] :
    HasLipschitzContinuousHessian L3 f where
  contDiff := Fact.out
  sndFDeriv_lipschitz := Fact.out

/-- The defining inequality for a Lipschitz-continuous Hessian is the operator-norm estimate
`‖D²f(x) - D²f(y)‖ ≤ L₃ ‖x - y‖` for the second Fréchet derivative. -/
theorem HasLipschitzContinuousHessian.sndFDeriv_norm_sub_le
    {L3 : NNReal} {f : E → ℝ} (hf : f ∈ C22[L3]) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ (L3 : ℝ) * ‖x - y‖ := by
  simpa using hf.sndFDeriv_lipschitz.norm_sub_le x y

section Hilbert

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace HasLipschitzContinuousHessian

/-- The inverse Riesz isometry sends continuous real linear functionals to their representing
vectors. -/
private abbrev rieszToPrimal : StrongDual ℝ X →L[ℝ] X :=
  (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- At a point of twice continuous differentiability, the Hessian is the second Fréchet derivative
postcomposed with the inverse Riesz isometry. -/
private theorem hessian_eq_riesz_sndFDeriv
    {f : X → ℝ} {x : X} (_hf : ContDiffAt ℝ 2 f x) :
    hessian f x = rieszToPrimal.comp (fderiv ℝ (fderiv ℝ f) x) := by
  rw [hessian_def]
  unfold gradient
  have hcomp :
      (fun y ↦ (InnerProductSpace.toDual ℝ X).symm (fderiv ℝ f y)) =
        (InnerProductSpace.toDual ℝ X).symm ∘ fderiv ℝ f := rfl
  rw [hcomp]
  exact LinearIsometryEquiv.comp_fderiv (InnerProductSpace.toDual ℝ X).symm

/-- On a real Hilbert space, `f ∈ C22[L₃]` gives the global Hessian-Lipschitz bound
`LipschitzWith L₃ (hessian f)`. -/
theorem lipschitz
    {L3 : NNReal} {f : X → ℝ} (hf : f ∈ C22[L3]) :
    LipschitzWith L3 (hessian f) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [hessian_eq_riesz_sndFDeriv (hf.contDiff.contDiffAt (x := x)),
    hessian_eq_riesz_sndFDeriv (hf.contDiff.contDiffAt (x := y))]
  calc
    ‖(rieszToPrimal.comp (fderiv ℝ (fderiv ℝ f) x)) -
        (rieszToPrimal.comp (fderiv ℝ (fderiv ℝ f) y))‖
        =
          ‖rieszToPrimal.comp
            (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y)‖ := by
          rw [ContinuousLinearMap.comp_sub]
    _ = ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
          exact LinearIsometry.norm_toContinuousLinearMap_comp
            (InnerProductSpace.toDual ℝ X).symm.toLinearIsometry
            (g := fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y)
    _ ≤ (L3 : ℝ) * ‖x - y‖ :=
      HasLipschitzContinuousHessian.sndFDeriv_norm_sub_le hf x y

/-- On a real Hilbert space, the defining inequality for `f ∈ C22[L₃]` is the operator-norm
estimate `‖∇² f(x) - ∇² f(y)‖ ≤ L₃ ‖x - y‖`. -/
theorem norm_sub_le
    {L3 : NNReal} {f : X → ℝ} (hf : f ∈ C22[L3]) (x y : X) :
    ‖hessian f x - hessian f y‖ ≤ (L3 : ℝ) * ‖x - y‖ := by
  simpa using HasLipschitzContinuousHessian.lipschitz hf |>.norm_sub_le x y

/-- The second Fréchet derivative is the Hessian postcomposed with the forward Riesz map. -/
private theorem sndFDeriv_eq_toDual_comp_hessian (f : X → ℝ) (x : X) :
    fderiv ℝ (fderiv ℝ f) x =
      (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap.comp (hessian f x) := by
  ext u v
  exact (hessian_inner f x u v).symm

/-- A globally twice continuously differentiable scalar field with the intrinsic operator bound
`‖∇² f(x) - ∇² f(y)‖ ≤ L₃ ‖x - y‖` belongs to `C22[L₃]`. -/
theorem of_contDiff_two_of_hessian_norm_sub_le
    {f : X → ℝ} {L3 : NNReal} (hf : ContDiff ℝ 2 f)
    (hhess : ∀ x y, ‖hessian f x - hessian f y‖ ≤ (L3 : ℝ) * ‖x - y‖) :
    f ∈ C22[L3] := by
  refine
    { contDiff := hf
      sndFDeriv_lipschitz := ?_ }
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  -- Rewrite the second Fréchet derivative through the intrinsic Hessian operator.
  rw [sndFDeriv_eq_toDual_comp_hessian f x,
    sndFDeriv_eq_toDual_comp_hessian f y]
  calc
    ‖(InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap.comp (hessian f x) -
        (InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap.comp (hessian f y)‖
        =
          ‖(InnerProductSpace.toDual ℝ X).toLinearIsometry.toContinuousLinearMap.comp
            (hessian f x - hessian f y)‖ := by
            rw [ContinuousLinearMap.comp_sub]
    _ = ‖hessian f x - hessian f y‖ := by
          exact (InnerProductSpace.toDual ℝ X).toLinearIsometry.norm_toContinuousLinearMap_comp
            (g := hessian f x - hessian f y)
    _ ≤ (L3 : ℝ) * ‖x - y‖ := hhess x y

omit [CompleteSpace X] in
/-- A uniform quadratic-form bound on a symmetric operator bounds its operator norm. -/
private theorem selfAdjoint_norm_le_of_quadratic_bound
    {T : X →L[ℝ] X} {s : ℝ}
    (hT : T.IsSymmetric)
    (hs : 0 ≤ s)
    (hquad : ∀ u : X, |inner ℝ (T u) u| ≤ s * ‖u‖ ^ (2 : ℕ)) :
    ‖T‖ ≤ s := by
  have hbound : ∀ u : X, |T.rayleighQuotient u| ≤ s := by
    intro u
    by_cases hu : u = 0
    · simpa [hu] using hs
    · have hu_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
        positivity
      rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply, abs_div,
        abs_of_nonneg (by positivity : 0 ≤ ‖u‖ ^ (2 : ℕ))]
      exact (div_le_iff₀ hu_pos).2 (by simpa using hquad u)
  -- The Rayleigh-quotient characterization turns the diagonal bound into an operator bound.
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT]
  exact ciSup_le hbound

/-- A globally `C²` scalar field belongs to `C22[L₃]` if the absolute quadratic form of
each Hessian difference at `x` and `y` is bounded by `L₃ * ‖x - y‖ * ‖h‖²` in every
direction `h`. -/
theorem of_contDiff_two_of_hessian_quadratic_sub_le
    {f : X → ℝ} {L3 : NNReal} (hf : ContDiff ℝ 2 f)
    (hhess : ∀ x y h,
      |inner ℝ ((hessian f x - hessian f y) h) h|
        ≤ (L3 : ℝ) * ‖x - y‖ * ‖h‖ ^ (2 : ℕ)) :
    f ∈ C22[L3] := by
  refine of_contDiff_two_of_hessian_norm_sub_le hf ?_
  intro x y
  have hsymm : (hessian f x - hessian f y).IsSymmetric :=
    (hessian_isSelfAdjoint (hf.contDiffAt (x := x))).isSymmetric.sub
      (hessian_isSelfAdjoint (hf.contDiffAt (x := y))).isSymmetric
  exact selfAdjoint_norm_le_of_quadratic_bound hsymm (by positivity) (hhess x y)

/-- If `f` has `M`-Lipschitz Hessian, then the intrinsic Hessians at `x` and `y` differ by at
most `M ‖y - x‖ I` in Loewner order. -/
theorem loewner_bounds
    {M : NNReal} {f : X → ℝ} (hf : f ∈ C22[M]) (x y : X) :
    let s : ℝ := (M : ℝ) * ‖y - x‖
    hessian f x - s • 1 ≤ hessian f y ∧
      hessian f y ≤ hessian f x + s • 1 := by
  let Δ : X →L[ℝ] X := hessian f y - hessian f x
  let s : ℝ := (M : ℝ) * ‖y - x‖
  have hΔ_symm : Δ.IsSymmetric := by
    dsimp [Δ]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (hessian_isSelfAdjoint (hf.contDiff.contDiffAt : ContDiffAt ℝ 2 f y))).sub
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (hessian_isSelfAdjoint (hf.contDiff.contDiffAt : ContDiffAt ℝ 2 f x)))
  have hΔ_norm : ‖Δ‖ ≤ s := by
    dsimp [Δ, s]
    exact HasLipschitzContinuousHessian.norm_sub_le hf y x
  have hquad_bound (u : X) :
      |inner ℝ (Δ u) u| ≤ s * ‖u‖ ^ (2 : ℕ) := by
    calc
      |inner ℝ (Δ u) u| ≤ ‖Δ u‖ * ‖u‖ := by
        simpa [real_inner_comm] using abs_real_inner_le_norm (Δ u) u
      _ ≤ (‖Δ‖ * ‖u‖) * ‖u‖ := by
        gcongr
        exact Δ.le_opNorm u
      _ = ‖Δ‖ * ‖u‖ ^ (2 : ℕ) := by ring
      _ ≤ s * ‖u‖ ^ (2 : ℕ) := by
        gcongr
  have hsI_symm : (s • (1 : X →L[ℝ] X)).IsSymmetric := by
    intro u v
    simp [real_inner_smul_left, real_inner_smul_right]
  have hupper_nonneg : 0 ≤ s • (1 : X →L[ℝ] X) - Δ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    constructor
    · exact hsI_symm.sub hΔ_symm
    · intro u
      have hu : inner ℝ (Δ u) u ≤ s * ‖u‖ ^ (2 : ℕ) := (abs_le.mp (hquad_bound u)).2
      have hrewrite :
          inner ℝ ((s • (1 : X →L[ℝ] X) - Δ) u) u =
            s * ‖u‖ ^ (2 : ℕ) - inner ℝ (Δ u) u := by
        simp [real_inner_smul_left, inner_sub_left]
      rw [hrewrite]
      linarith
  have hlower_nonneg : 0 ≤ s • (1 : X →L[ℝ] X) + Δ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
    constructor
    · exact hsI_symm.add hΔ_symm
    · intro u
      have hu : -(s * ‖u‖ ^ (2 : ℕ)) ≤ inner ℝ (Δ u) u := (abs_le.mp (hquad_bound u)).1
      have hrewrite :
          inner ℝ ((s • (1 : X →L[ℝ] X) + Δ) u) u =
            s * ‖u‖ ^ (2 : ℕ) + inner ℝ (Δ u) u := by
        simp [real_inner_smul_left, inner_add_left]
      rw [hrewrite]
      linarith
  constructor
  · rw [ContinuousLinearMap.le_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp <| by
      dsimp [Δ, s] at hlower_nonneg ⊢
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hlower_nonneg
  · rw [ContinuousLinearMap.le_def]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp <| by
      dsimp [Δ, s] at hupper_nonneg ⊢
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hupper_nonneg

end HasLipschitzContinuousHessian

/-- A real-valued function is twice continuously differentiable on the open convex set `𝓕`
and its Hessian operator is `L`-Lipschitz there, with respect to the ambient norm and the
induced operator norm. -/
class HessianLipschitzOn (L : NNReal) (𝓕 : Set X) (f : X → ℝ) : Prop where
  /-- The domain `𝓕` is open. -/
  isOpen : IsOpen 𝓕
  /-- The domain `𝓕` is convex. -/
  convex : Convex ℝ 𝓕
  /-- The function is twice continuously differentiable on `𝓕`. -/
  contDiffOn : ContDiffOn ℝ 2 f 𝓕
  /-- The Hessian map `x ↦ ∇² f(x)` is `L`-Lipschitz on `𝓕`. -/
  lipschitz : LipschitzOnWith L (_root_.hessian f) 𝓕

/-- A globally twice continuously differentiable function with an `L`-Lipschitz Hessian
has the same Hessian Lipschitz bound on every open convex set. -/
theorem HasLipschitzContinuousHessian.toHessianLipschitzOn
    {L : NNReal} {𝓕 : Set X} {f : X → ℝ} (hf : HasLipschitzContinuousHessian L f)
    (h_open : IsOpen 𝓕) (h_convex : Convex ℝ 𝓕) :
    HessianLipschitzOn L 𝓕 f :=
  { isOpen := h_open
    convex := h_convex
    contDiffOn := hf.contDiff.contDiffOn
    lipschitz := (HasLipschitzContinuousHessian.lipschitz hf).lipschitzOnWith }

/-- A `HessianLipschitzOn L 𝓕 f` hypothesis supplies the `L`-Lipschitz bound on the
Hessian map over `𝓕` as a `Fact`. -/
instance HessianLipschitzOn.factLipschitzOnWith
    {L : NNReal} {𝓕 : Set X} {f : X → ℝ} [hf : HessianLipschitzOn L 𝓕 f] :
    Fact (LipschitzOnWith L (hessian f) 𝓕) where
  out := hf.lipschitz

/-- A globally twice continuously differentiable function with an `L`-Lipschitz Hessian
satisfies `HessianLipschitzOn` on the whole space. -/
instance HasLipschitzContinuousHessian.hessianLipschitzOn_univ
    {L : NNReal} {f : X → ℝ} [hf : HasLipschitzContinuousHessian L f] :
    HessianLipschitzOn L Set.univ f :=
  hf.toHessianLipschitzOn isOpen_univ convex_univ

namespace HessianLipschitzOn

/-- The Hessian map of a `HessianLipschitzOn` function is continuous on the domain. -/
theorem continuousOn_hessian
    {L : NNReal} {𝓕 : Set X} {f : X → ℝ} (hf : HessianLipschitzOn L 𝓕 f) :
    ContinuousOn (hessian f) 𝓕 :=
  hf.lipschitz.continuousOn

/-- A `HessianLipschitzOn` function is twice continuously differentiable at every
point of its open domain. -/
theorem contDiffAt
    {L : NNReal} {𝓕 : Set X} {f : X → ℝ} (hf : HessianLipschitzOn L 𝓕 f)
    {x : X} (hx : x ∈ 𝓕) :
    ContDiffAt ℝ 2 f x :=
  hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)

/-- The Hessian Lipschitz bound on `𝓕` gives the operator-norm inequality
`‖∇² f(x) - ∇² f(y)‖ ≤ L ‖x - y‖` for points `x, y ∈ 𝓕`. -/
theorem norm_sub_le
    {L : NNReal} {𝓕 : Set X} {f : X → ℝ} (hf : HessianLipschitzOn L 𝓕 f)
    {x y : X} (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    ‖hessian f x - hessian f y‖ ≤ (L : ℝ) * ‖x - y‖ := by
  simpa only [dist_eq_norm] using hf.lipschitz.dist_le_mul x hx y hy

variable {L : NNReal} {𝓕 : Set X} {f : X → ℝ}

/-- The gradient of a function with Lipschitz Hessian on an open convex domain is continuous
on that domain. -/
theorem continuousOn_gradient (hf : HessianLipschitzOn L 𝓕 f) :
    ContinuousOn (∇ f) 𝓕 := by
  intro z hz
  exact (hf.contDiffAt hz).differentiableAt_gradient_of_two.continuousAt.continuousWithinAt

/-- At every point of the domain, the Fréchet derivative of the gradient is the Hessian. -/
private theorem gradient_hasFDerivAt (hf : HessianLipschitzOn L 𝓕 f)
    {z : X} (hz : z ∈ 𝓕) : HasFDerivAt (∇ f) (hessian f z) z := by
  rw [hessian_def]
  exact (hf.contDiffAt hz).differentiableAt_gradient_of_two.hasFDerivAt

/-- Integrating the Hessian applied to the displacement along a feasible segment gives
the gradient increment between its endpoints. -/
private theorem segment_gradient_integral_eq (hf : HessianLipschitzOn L 𝓕 f)
    (x y : X) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    ∇ f y - ∇ f x = ∫ t in 0..1, hessian f (AffineMap.lineMap x y t) (y - x) := by
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) 𝓕 :=
    fun _ ht ↦ hf.convex.lineMap_mem hx hy ht
  have hline : Continuous (AffineMap.lineMap x y : ℝ → X) := AffineMap.lineMap_continuous
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ∇ f (AffineMap.lineMap x y s))
        (hessian f (AffineMap.lineMap x y t) (y - x)) t := by
    intro t ht
    exact (gradient_hasFDerivAt hf (hmaps (Set.Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      AffineMap.hasDerivAt_lineMap
  have hcont := (hf.continuousOn_hessian.comp hline.continuousOn hmaps).clm_apply
    (continuousOn_const (c := y - x))
  have hgrad := hf.continuousOn_gradient.comp hline.continuousOn hmaps
  symm
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (show (0 : ℝ) ≤ 1 by norm_num) hgrad hderiv
    (hcont.intervalIntegrable_of_Icc (by norm_num))

/-- The Hessian Lipschitz bound controls its change along a feasible segment, applied to the
displacement `y - x`, by `L * t * ‖y - x‖²`. -/
private theorem segment_hessian_action_bound (hf : HessianLipschitzOn L 𝓕 f)
    (x y : X) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(hessian f (AffineMap.lineMap x y t) - hessian f x) (y - x)‖ ≤
      (L : ℝ) * t * ‖y - x‖ ^ (2 : ℕ) := by
  have hnorm : ‖hessian f (AffineMap.lineMap x y t) - hessian f x‖ ≤
      (L : ℝ) * (t * ‖y - x‖) := by
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht.1] using hf.norm_sub_le (hf.convex.lineMap_mem hx hy ht) hx
  calc
    ‖(hessian f (AffineMap.lineMap x y t) - hessian f x) (y - x)‖
      ≤ ‖hessian f (AffineMap.lineMap x y t) - hessian f x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((L : ℝ) * (t * ‖y - x‖)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = (L : ℝ) * t * ‖y - x‖ ^ (2 : ℕ) := by ring

/-- For points `x, y` of a domain with `L`-Lipschitz Hessian, the norm of the first-order
Taylor remainder of the gradient at `x` is bounded by `(L / 2) * ‖y - x‖²`. -/
theorem gradient_deviation_le (hf : HessianLipschitzOn L 𝓕 f)
    (x y : X) (hx : x ∈ 𝓕) (hy : y ∈ 𝓕) :
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤
      ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  let d : X := y - x
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hmaps : Set.MapsTo (AffineMap.lineMap x y) (Set.Icc (0 : ℝ) 1) 𝓕 :=
    fun _ ht ↦ hf.convex.lineMap_mem hx hy ht
  have hline : Continuous (AffineMap.lineMap x y : ℝ → X) := AffineMap.lineMap_continuous
  have hcontH := hf.continuousOn_hessian.comp hline.continuousOn hmaps
  have hintIntegrand :
      IntervalIntegrable (fun t : ℝ ↦ (hessian f (AffineMap.lineMap x y t) - hessian f x) d)
        MeasureTheory.volume 0 1 :=
    ((hcontH.sub continuousOn_const).clm_apply continuousOn_const).intervalIntegrable_of_Icc h01
  have hintBound : IntervalIntegrable (fun t : ℝ ↦ (L : ℝ) * t * ‖d‖ ^ (2 : ℕ))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.mul continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hmono :
      (∫ t in 0..1, ‖(hessian f (AffineMap.lineMap x y t) - hessian f x) d‖)
        ≤ ∫ t in 0..1, (L : ℝ) * t * ‖d‖ ^ (2 : ℕ) :=
    intervalIntegral.integral_mono_on h01 hintIntegrand.norm hintBound
      (fun _ ht ↦ segment_hessian_action_bound hf x y hx hy ht)
  have hrewrite : ∇ f y - ∇ f x - hessian f x d =
      ∫ t in 0..1, (hessian f (AffineMap.lineMap x y t) - hessian f x) d := by
    rw [segment_gradient_integral_eq hf x y hx hy]
    have hconst : ∫ t in 0..1, hessian f x d = hessian f x d := by simp
    have hintSegment : IntervalIntegrable (fun t : ℝ ↦ hessian f (AffineMap.lineMap x y t) d)
        MeasureTheory.volume 0 1 :=
      (hcontH.clm_apply continuousOn_const).intervalIntegrable_of_Icc h01
    have hconstInt : IntervalIntegrable (fun _ : ℝ ↦ hessian f x d) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    simpa only [sub_apply, hconst] using (intervalIntegral.integral_sub hintSegment hconstInt).symm
  rw [hrewrite]
  calc
    ‖∫ t in 0..1, (hessian f (AffineMap.lineMap x y t) - hessian f x) d‖
      ≤ ∫ t in 0..1, ‖(hessian f (AffineMap.lineMap x y t) - hessian f x) d‖ :=
        intervalIntegral.norm_integral_le_integral_norm h01
    _ ≤ ∫ t in 0..1, (L : ℝ) * t * ‖d‖ ^ (2 : ℕ) := hmono
    _ = ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
      calc
        (∫ t in 0..1, (L : ℝ) * t * ‖d‖ ^ (2 : ℕ))
          = ∫ t in 0..1, ((L : ℝ) * ‖d‖ ^ (2 : ℕ)) * t := by
            apply intervalIntegral.integral_congr
            intro t _
            ring
        _ = ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring

end HessianLipschitzOn

namespace HasLipschitzContinuousHessian

variable {M : NNReal} {f : X → ℝ}

/-- The norm of the first-order Taylor remainder of the gradient of a function in `C22[M]`
is bounded by `(M / 2) ‖y - x‖²`. -/
theorem gradient_remainder_le
    (hf : f ∈ C22[M]) (x y : X) :
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤
      ((M : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  exact HessianLipschitzOn.gradient_deviation_le
    (HasLipschitzContinuousHessian.hessianLipschitzOn_univ (hf := hf))
    x y (Set.mem_univ x) (Set.mem_univ y)

end HasLipschitzContinuousHessian

end Hilbert
