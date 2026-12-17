/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.ConeCompositionBarrier.Graph
public import ReasLib.Analysis.Convex.ConeCompositionBarrier.Pullback
public import ReasLib.Analysis.Convex.BetaCompatibility
import ReasLib.Analysis.Convex.SelfConcordance.Affine
import Mathlib.Tactic.Linarith

/-! # Cone-compatible composition in all variables -/

public section

open Set ReasLib
open scoped Gradient

namespace ConvexAnalysis.ConeGraph

open scoped HessianLocalNorm

variable {A B X Y : Type*}
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : Set X} {K : ConvexCone ℝ Y} {ξ : X → Y} {S : Set B}
  {p : A →L[ℝ] X} {i : Y →L[ℝ] B} {q : A →L[ℝ] B}
  {F : X → ℝ} {Φ : B → ℝ} {ν μ β : NNReal}

omit [CompleteSpace X] in
/-- The outer term is convex on the strict graph even without a penalty.
This also supplies a lower affine bound near a finite boundary point. -/
theorem convexOn_outer
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hΦ : IsSelfConcordantBarrierOnWith (interior S) μ Φ)
    (hS : Convex ℝ S) (hr : ∀ s ∈ K, ∀ y ∈ S, y + i s ∈ S)
    (hrec : ∀ y ∈ interior S, ∀ s ∈ K, inner ℝ (∇ Φ y) (i s) ≤ 0) :
    ConvexOn ℝ ((p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior S))
      (Φ ∘ graph p i q ξ) := by
  have hd := hΦ.toIsStandardSelfConcordantOn
  have hs := hd.contDiffOn.comp ((smooth (p := p) (q := q) (i := i) hξ).mono
    (inter_subset_left (t := graph p i q ξ ⁻¹' interior S))) (fun _ h => h.2)
  refine (convexOn_iff_hessian_quadratic_form_nonneg (isOpen hξ)
    (convex hξ hS hr) (hs.of_le (by norm_num))).2 ?_
  rintro x ⟨hx,hy⟩ h
  have he : secondDirectionalFDeriv (graph p i q ξ) x h =
      i (secondDirectionalFDeriv ξ (p x) (p h)) :=
    higher hξ hx h (n := 1) (by decide) (by norm_num)
  have hg := (smooth (p := p) (q := q) (i := i) hξ).contDiffAt
    ((isOpen_interior.preimage p.continuous).mem_nhds hx)
  have hn := hrec _ hy _ (hξ.neg_iteratedFDeriv_two_mem hx (p h))
  rw [map_neg, inner_neg_right, neg_nonpos] at hn
  rw [real_inner_comm, hessian_diagonal_comp hg
    (hd.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hy)), he]
  exact add_nonneg (hd.hessian_posSemidef hy _) hn

/-- Cone composition on the strictly feasible graph. The final premise is
the local-norm inequality for the indicated recession directions of the outer
barrier. In particular, no estimate for a derivative of the composed function
is assumed. -/
theorem barrier
    (hξ : IsThreeTimesContDiffConcaveOnWith Q K ξ)
    (hc : IsBetaCompatibleWith Q K F β ξ)
    (hF : IsSelfConcordantBarrierOnWith (interior Q) ν F)
    (hΦ : IsSelfConcordantBarrierOnWith (interior S) μ Φ)
    (hS : Convex ℝ S) (hr : ∀ s ∈ K, ∀ y ∈ S, y + i s ∈ S)
    (hrec : ∀ y ∈ interior S, ∀ s ∈ K, ‖i s‖[Φ; y] ≤ inner ℝ (-∇ Φ y) (i s)) :
    IsSelfConcordantBarrierOnWith
      ((p ⁻¹' interior Q) ∩ (graph p i q ξ ⁻¹' interior S))
      (μ + β^3*ν) (Φ ∘ graph p i q ξ + (β : ℝ)^3 • (F ∘ p)) := by
  have hFp : IsSelfConcordantBarrierOnWith (p ⁻¹' interior Q) ν (F ∘ p) :=
    hF.comp_continuousAffineMap p.toContinuousAffineMap
  refine hFp.pullback_add hΦ (isOpen hξ) (convex hξ hS hr)
    inter_subset_left (fun _ h => h.2) ((smooth hξ).mono inter_subset_left)
    hc.one_le_parameter ?_ ?_
  · rintro x ⟨hx,hy⟩ h
    have he : secondDirectionalFDeriv (graph p i q ξ) x h =
        i (secondDirectionalFDeriv ξ (p x) (p h)) :=
      higher hξ hx h (n := 1) (by decide) (by norm_num)
    have hr' := hrec _ hy _ (hξ.neg_iteratedFDeriv_two_mem hx (p h))
    rw [he]
    simpa only [map_neg, hessianLocalNorm_def, inner_neg_left, inner_neg_right,
      neg_neg, secondDirectionalFDeriv] using hr'
  · rintro x ⟨hx,hy⟩ h
    have hx' : p x ∈ interior Q := hx
    have hs := hF.toIsStandardSelfConcordantOn
    have hn : ‖h‖[F ∘ p; x] = ‖p h‖[F; p x] :=
      hessianLocalNorm_comp_affine F p.toContinuousAffineMap x h
        ((hs.contDiffOn.contDiffAt (isOpen_interior.mem_nhds hx')).of_le (by norm_num))
    have h₂ : secondDirectionalFDeriv (graph p i q ξ) x h =
        i (secondDirectionalFDeriv ξ (p x) (p h)) :=
      higher hξ hx h (n := 1) (by decide) (by norm_num)
    have h₃ : thirdDirectionalFDeriv (graph p i q ξ) x h =
        i (thirdDirectionalFDeriv ξ (p x) (p h)) :=
      higher hξ hx h (n := 2) (by decide) (by norm_num)
    have hdual (s : Y) (h : s ∈ K) :
        0 ≤ inner ℝ (-∇ Φ (graph p i q ξ x)) (i s) :=
      (hessianLocalNorm_nonneg _ _ _).trans (hrec _ hy s h)
    have hplus := hdual _ (hc.compatibility_bound_sign_reversal hx' (p h))
    have hminus := hdual _ (hc.compatibility_bound hx' (p h))
    simp only [map_sub, map_add, map_smul, map_neg, inner_add_right, inner_sub_right,
      real_inner_smul_right, inner_neg_left, inner_neg_right] at hplus hminus
    rw [hn, h₂, h₃, abs_le]
    constructor <;> linarith only [hplus, hminus]

end ConvexAnalysis.ConeGraph
