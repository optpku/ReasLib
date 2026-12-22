/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Block
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
import ReasLib.Optimization.Proximal.MoreauEnvelope
import ReasLib.Optimization.Proximal.Nonexpansive
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Descent under a block proximal-gradient update

A Lipschitz bound along a coordinate slice gives a quadratic upper model for the
smooth term. Minimizing the model plus the active penalty gives sufficient decrease
for the full separable objective, measured by the squared step length or the squared
norm of the block gradient mapping.

The module also relates block gradients to the ambient derivative and bounds changes
in the partial gradient mapping when the inactive coordinates vary.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 11.
-/

@[expose] public section

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- Fix a block index `i` and a base point `x`, and suppose the
admissible one-block slice domain
`{d | block_coordinate_update x i d ∈ interior (effective_domain f)}` is convex. If the `i`-th
slice `d ↦ f (block_coordinate_update x i d)` is `L`-smooth on that admissible slice domain and has gradient
`block_gradient i x` at `d = 0`, then the block update satisfies the quadratic upper model
`f (block_coordinate_update x i d) ≤ f x + ⟪block_gradient i x, d⟫ + (L / 2) ‖d‖²`
whenever both endpoints lie in `interior (effective_domain f)`. -/
theorem block_coordinate_descent_lemma_of_slice_smooth
    (f : ((i : ι) → Ei i) → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (L : NNReal)
    (i : ι) [CompleteSpace (Ei i)]
    {x : (j : ι) → Ei j}
    (h_slice_convex :
      Convex ℝ {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)})
    (h_slice_smooth :
      is_l_smooth_on
        (block_coordinate_slice f x i)
        {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)}
        L)
    (h_block_gradient_spec :
      HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0)
    {d : Ei i}
    (hx : x ∈ interior (effective_domain f))
    (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
    (f (block_coordinate_update x i d)).toReal ≤
      (f x).toReal + inner ℝ (block_gradient i x) d + ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
  have h0 :
      (0 : Ei i) ∈ {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)} := by
    simpa [block_coordinate_update] using hx
  have hdescent :=
    is_l_smooth_on_descent_lemma h_slice_convex h_slice_smooth h0 hxd
  simpa
      [block_coordinate_slice_apply, block_coordinate_update, h_block_gradient_spec.gradient] using
    hdescent

namespace IsBlockProximalGradientProblem

variable [Fintype ι]
variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Li : (i : ι) → PosReal}

omit [Fintype ι] in
private theorem block_coordinate_update_combo
    (x : (j : ι) → Ei j) (i : ι) (d e : Ei i) {a b : ℝ} (hab : a + b = 1) :
    a • block_coordinate_update x i d + b • block_coordinate_update x i e =
      block_coordinate_update x i (a • d + b • e) := by
  classical
  ext j
  by_cases hji : j = i
  · subst j
    calc
      a • block_coordinate_update x i d i + b • block_coordinate_update x i e i
          = (a • x i + b • x i) + (a • d + b • e) := by
              simp [block_coordinate_update, smul_add, add_assoc, add_left_comm, add_comm]
      _ = (a + b) • x i + (a • d + b • e) := by rw [← add_smul]
      _ = x i + (a • d + b • e) := by simp [hab]
      _ = block_coordinate_update x i (a • d + b • e) i := by
            simp [block_coordinate_update]
  · calc
      a • block_coordinate_update x i d j + b • block_coordinate_update x i e j
          = a • x j + b • x j := by simp [block_coordinate_update, hji]
      _ = (a + b) • x j := by rw [← add_smul]
      _ = block_coordinate_update x i (a • d + b • e) j := by
            simp [block_coordinate_update, hji, hab]

omit [Fintype ι] in
/-- Convexity of the effective domain makes the admissible one-block slice through
`x` convex for any selected block `i`. -/
theorem blockCoordinateSliceDomainConvexOfConvexEffectiveDomain
    {x : (j : ι) → Ei j} (i : ι)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f)) :
    Convex ℝ {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)} := by
  let hinterior : Convex ℝ (interior (effective_domain f)) :=
    hf_effective_domain_convex.interior
  intro d hd e he a b ha hb hab
  change block_coordinate_update x i (a • d + b • e) ∈ interior (effective_domain f)
  rw [← block_coordinate_update_combo x i d e hab]
  exact hinterior hd he ha hb hab

omit [∀ i, InnerProductSpace ℝ (Ei i)] [Fintype ι] in
private theorem block_coordinate_update_update_sub
    (x : (j : ι) → Ei j) (i : ι) (d e : Ei i) :
    block_coordinate_update (block_coordinate_update x i d) i (e - d) =
      block_coordinate_update x i e := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [block_coordinate_update, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp [block_coordinate_update, hji]

omit [∀ i, InnerProductSpace ℝ (Ei i)] [Fintype ι] in
private theorem block_coordinate_update_update
    (x : (j : ι) → Ei j) (i : ι) (d e : Ei i) :
    block_coordinate_update (block_coordinate_update x i d) i e =
      block_coordinate_update x i (d + e) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [block_coordinate_update, add_left_comm, add_comm]
  · simp [block_coordinate_update, hji]

/-- Re-centering the one-block slice at `d` identifies its gradient with the block gradient at the updated point `block_coordinate_update x i d`. -/
theorem block_coordinate_slice_hasGradientAt
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (j : ι) → Ei j} {d : Ei i}
    (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
    HasGradientAt
      (block_coordinate_slice f x i)
      (block_gradient i (block_coordinate_update x i d))
      d := by
  let y := block_coordinate_update x i d
  have hy :
      block_coordinate_slice f y i =
        fun e : Ei i ↦ block_coordinate_slice f x i (d + e) := by
    funext e
    simp [y, block_coordinate_slice_apply, block_coordinate_update_update]
  have hshift :
      HasGradientAt
        (fun e : Ei i ↦ block_coordinate_slice f x i (d + e))
        (block_gradient i y)
        0 := by
    have hbase :
        HasGradientAt
          (block_coordinate_slice f y i)
          (block_gradient i y)
          0 :=
      hproblem.block_partial_gradient_hasGradientAt i hxd
    rw [hy] at hbase
    exact hbase
  rw [hasGradientAt_iff_hasFDerivAt] at hshift ⊢
  simpa using! (hasFDerivAt_comp_add_left d).1 hshift

/-- If the block gradient is `M`-Lipschitz along admissible updates in block `i`, the frozen
one-block slice is `M`-smooth on the displacements that keep the point in the interior of
the effective domain. -/
theorem blockCoordinateSliceIsLSmoothOnOfBlockLipschitz
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] (M : PosReal) {x : (j : ι) → Ei j}
    (h_block_gradient_lipschitz :
      ∀ (x : (i : ι) → Ei i) (d : Ei i)
        (_ : x ∈ interior (effective_domain f))
        (_ : block_coordinate_update x i d ∈ interior (effective_domain f)),
          ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
            (M : ℝ) * ‖d‖) :
    is_l_smooth_on
      (block_coordinate_slice f x i)
      {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)}
      (PosReal.toNNReal M) := by
  rw [is_l_smooth_on_iff_forall_norm_sub_le]
  refine ⟨?_, ?_⟩
  · intro d hd
    -- The gradient of the recentered slice is the chosen block gradient at the updated point.
    exact (hproblem.block_coordinate_slice_hasGradientAt i hd).differentiableAt
  · intro d hd e he
    have hde :
        block_coordinate_update (block_coordinate_update x i d) i (e - d) =
          block_coordinate_update x i e :=
      block_coordinate_update_update_sub x i d e
    have he' :
        block_coordinate_update (block_coordinate_update x i d) i (e - d) ∈
          interior (effective_domain f) := by
      rw [hde]
      exact he
    have hlip :=
      h_block_gradient_lipschitz
        (block_coordinate_update x i d)
        (e - d)
        hd
        he'
    have hdgrad :
        HasGradientAt
          (block_coordinate_slice f x i)
          (block_gradient i (block_coordinate_update x i d))
          d :=
      hproblem.block_coordinate_slice_hasGradientAt i hd
    have hegrad :
        HasGradientAt
          (block_coordinate_slice f x i)
          (block_gradient i (block_coordinate_update x i e))
          e :=
      hproblem.block_coordinate_slice_hasGradientAt i he
    -- Rewrite the second updated state back to the direct update at `e`.
    simpa [hde, hdgrad.gradient, hegrad.gradient, norm_sub_rev] using hlip

/-- A block-gradient Lipschitz law implies that the frozen one-block slice is
`L_i`-smooth on its natural admissible domain. -/
theorem block_coordinate_slice_is_l_smooth_on
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (j : ι) → Ei j} :
    is_l_smooth_on
      (block_coordinate_slice f x i)
      {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)}
      (PosReal.toNNReal (Li i)) :=
  hproblem.blockCoordinateSliceIsLSmoothOnOfBlockLipschitz i (Li i)
    (fun _ _ hx hxd ↦ hproblem.block_partial_gradient_lipschitz i hx hxd)

/-- Proximal optimality bounds the smooth linear term along the one-block displacement by
the decrease in the real block penalty minus `M` times the squared displacement norm. -/
theorem proxPointLinearTermLeToReal
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [ProperSpace (Ei i)] (M : PosReal)
    (x : effective_domain (separableSum g)) :
    let x' : (j : ι) → Ei j := x
    let xPlus := hproblem.prox_point M i x'
    inner ℝ (block_gradient i x') (xPlus - x' i) ≤
      -(M : ℝ) * ‖xPlus - x' i‖ ^ (2 : ℕ) +
        (g i (x' i)).toReal - (g i xPlus).toReal := by
  let x' : (j : ι) → Ei j := x
  let xPlus := hproblem.prox_point M i x'
  let z : Ei i := x' i - (1 / M : ℝ) • block_gradient i x'
  have hprox :
      prox[((((1 / M : PosReal) : EReal) • g i))] z = {xPlus} := by
    -- Expand the owner-level prox point back to the singleton proximal set.
    simpa [x', xPlus, z] using hproblem.prox_point_eq_singleton M i x'
  rcases scaled_prox_singleton_support_of_proper_convex
      (f := g i)
      (μ := 1 / M)
      (hproblem.block_g_proper i)
      (hproblem.block_g_convex i)
      z
      xPlus
      hprox with
    ⟨hxPlus_eff, hsupport⟩
  have hxi :
      x' i ∈ effective_domain (g i) :=
    block_mem_effective_domain_of_mem_separableSum_effective_domain
      g
      hproblem.block_g_proper
      x.2
      i
  have hx_val :
      g i (x' i) = (((g i (x' i)).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxi).ne
        ((hproblem.block_g_proper i).ne_bot _)).symm
  have hxPlus_val :
      g i xPlus = (((g i xPlus).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hxPlus_eff).ne
        ((hproblem.block_g_proper i).ne_bot _)).symm
  have hsupport_real :
      inner ℝ ((1 / (1 / M : PosReal) : ℝ) • (z - xPlus)) (x' i - xPlus) ≤
        (g i (x' i)).toReal - (g i xPlus).toReal := by
    have hsupportE := hsupport (x' i) hxi
    rw [hx_val, hxPlus_val] at hsupportE
    have hsupportE' :
        (((inner ℝ ((1 / (1 / M : PosReal) : ℝ) • (z - xPlus)) (x' i - xPlus) : ℝ)) : EReal) ≤
          ((((g i (x' i)).toReal - (g i xPlus).toReal : ℝ)) : EReal) := by
      simpa [EReal.coe_sub] using hsupportE
    exact EReal.coe_le_coe_iff.mp hsupportE'
  have hM :
      (1 / (1 / M : PosReal) : ℝ) = (M : ℝ) := by
    simp
  have hleft :
      inner ℝ ((1 / (1 / M : PosReal) : ℝ) • (z - xPlus)) (x' i - xPlus) =
        (M : ℝ) * ‖x' i - xPlus‖ ^ (2 : ℕ) -
          inner ℝ (block_gradient i x') (x' i - xPlus) := by
    -- Expanding the forward point isolates the residual square and the linear gradient term.
    have hz_sub :
        z - xPlus = (x' i - xPlus) - (1 / M : ℝ) • block_gradient i x' := by
      dsimp [z]
      abel
    rw [hM, hz_sub, smul_sub, inner_sub_left]
    have hnorm :
        inner ℝ ((M : ℝ) • (x' i - xPlus)) (x' i - xPlus) =
          (M : ℝ) * ‖x' i - xPlus‖ ^ (2 : ℕ) := by
      calc
        inner ℝ ((M : ℝ) • (x' i - xPlus)) (x' i - xPlus) =
            (starRingEnd ℝ) (M : ℝ) * inner ℝ (x' i - xPlus) (x' i - xPlus) := by
          rw [inner_smul_left]
        _ = (M : ℝ) * ‖x' i - xPlus‖ ^ (2 : ℕ) := by
          simp
    have hgrad :
        inner ℝ ((M : ℝ) • ((1 / M : ℝ) • block_gradient i x')) (x' i - xPlus) =
          inner ℝ (block_gradient i x') (x' i - xPlus) := by
      rw [smul_smul]
      have hcancel : ((M : ℝ) * (1 / M : ℝ)) = 1 := by
        field_simp [show (M : ℝ) ≠ 0 by exact (PosReal.coe_pos M).ne']
      rw [hcancel, one_smul]
    rw [hnorm, hgrad]
  have haux :
      -inner ℝ (block_gradient i x') (x' i - xPlus) ≤
        -(M : ℝ) * ‖x' i - xPlus‖ ^ (2 : ℕ) +
          (g i (x' i)).toReal - (g i xPlus).toReal := by
    rw [hleft] at hsupport_real
    linarith
  have hdir :
      inner ℝ (block_gradient i x') (xPlus - x' i) =
        -inner ℝ (block_gradient i x') (x' i - xPlus) := by
    have hsub : xPlus - x' i = -(x' i - xPlus) := by
      abel
    rw [hsub, inner_neg_right]
  -- Replace the forward displacement by the negative residual and use norm symmetry.
  simpa [x', xPlus, hdir, norm_sub_rev] using haux

/-- On the effective domain of the block-separable regularizer, its extended-real value is the
coerced real sum of its coordinate values. -/
theorem separableSumEqCoeToRealSum
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    separableSum g x = ((((∑ j, (g j (x j)).toReal : ℝ)) : ℝ) : EReal) :=
  separableSum_eq_coe_sum_toReal_of_mem_effective_domain g hproblem.block_g_proper hx

/-- A real decrease inequality for the smooth term and active block penalty implies the
corresponding extended-real inequality for the full composite objective when both points
lie in the regularizer domain and in the interior of the smooth effective domain. -/
theorem fullObjectiveSufficientDecreaseOfActiveRealInequality
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {i : ι} {x : (j : ι) → Ei j} {yi : Ei i} {c : ℝ}
    (hxg : x ∈ effective_domain (separableSum g))
    (hyg : block_coordinate_update x i (yi - x i) ∈ effective_domain (separableSum g))
    (hx : x ∈ interior (effective_domain f))
    (hy : block_coordinate_update x i (yi - x i) ∈ interior (effective_domain f))
    (hreal :
      c + (f (block_coordinate_update x i (yi - x i))).toReal + (g i yi).toReal ≤
        (f x).toReal + (g i (x i)).toReal) :
    (((c : ℝ) : EReal)) + (f + separableSum g) (block_coordinate_update x i (yi - x i)) ≤ (f + separableSum g) x := by
  classical
  let y := block_coordinate_update x i (yi - x i)
  have hsum_x :
      separableSum g x = ((((∑ j, (g j (x j)).toReal : ℝ)) : ℝ) : EReal) :=
    separableSum_eq_coe_sum_toReal_of_mem_effective_domain g hproblem.block_g_proper hxg
  have hsum_y :
      separableSum g y = ((((∑ j, (g j (y j)).toReal : ℝ)) : ℝ) : EReal) :=
    separableSum_eq_coe_sum_toReal_of_mem_effective_domain g hproblem.block_g_proper hyg
  have hsum_x_split :
      ∑ j, (g j (x j)).toReal =
        (g i (x i)).toReal +
          Finset.sum (Finset.univ.erase i) (fun j ↦ (g j (x j)).toReal) := by
    symm
    exact Finset.add_sum_erase Finset.univ (fun j ↦ (g j (x j)).toReal) (Finset.mem_univ i)
  have hsum_y_split :
      ∑ j, (g j (y j)).toReal =
        (g i yi).toReal +
          Finset.sum (Finset.univ.erase i) (fun j ↦ (g j (x j)).toReal) := by
    calc
      ∑ j, (g j (y j)).toReal =
          (g i (y i)).toReal +
            Finset.sum (Finset.univ.erase i) (fun j ↦ (g j (y j)).toReal) := by
            symm
            exact
              Finset.add_sum_erase
                Finset.univ
                (fun j ↦ (g j (y j)).toReal)
                (Finset.mem_univ i)
      _ = (g i yi).toReal +
            Finset.sum (Finset.univ.erase i) (fun j ↦ (g j (x j)).toReal) := by
        congr 1
        · simp [y, sub_eq_add_neg, add_left_comm]
        · refine Finset.sum_congr rfl ?_
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [y, block_coordinate_update_apply_ne, hji]
  have hreal_full :
      c + ((f y).toReal + (∑ j, (g j (y j)).toReal)) ≤
        (f x).toReal + (∑ j, (g j (x j)).toReal) := by
    rw [hsum_x_split, hsum_y_split]
    linarith
  have hfx_val :
      f x = (((f x).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset hx)).ne
        (hproblem.f_ne_bot x)).symm
  have hfy_val :
      f y = (((f y).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset hy)).ne
        (hproblem.f_ne_bot y)).symm
  have hF_x :
      (f + separableSum g) x = ((((f x).toReal + (∑ j, (g j (x j)).toReal) : ℝ)) : EReal) := by
    rw [Pi.add_apply, hfx_val, hsum_x]
    simp [EReal.coe_add]
  have hF_y :
      (f + separableSum g) y = ((((f y).toReal + (∑ j, (g j (y j)).toReal) : ℝ)) : EReal) := by
    rw [Pi.add_apply, hfy_val, hsum_y]
    simp [EReal.coe_add]
  have hreal_fullE :
      ((((c + ((f y).toReal + (∑ j, (g j (y j)).toReal)) : ℝ)) : EReal)) ≤
        ((((f x).toReal + (∑ j, (g j (x j)).toReal) : ℝ)) : EReal) :=
    EReal.coe_le_coe hreal_full
  rw [hF_x, hF_y]
  simpa [EReal.coe_add, add_assoc] using hreal_fullE

/-- If the smooth effective domain is convex, contains the regularizer domain in its interior,
and the `i`-th block gradient is `M`-Lipschitz along admissible block updates, the one-block
proximal-gradient update decreases the composite objective by at least
`(1 / (2 * M))` times the squared norm of the block gradient mapping. -/
theorem block_partial_gradient_sufficient_decrease_of_block_lipschitz
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (i : ι) [ProperSpace (Ei i)] (M : PosReal)
    (h_block_gradient_lipschitz :
      ∀ (x : (i : ι) → Ei i) (d : Ei i)
        (_ : x ∈ interior (effective_domain f))
        (_ : block_coordinate_update x i d ∈ interior (effective_domain f)),
          ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
            (M : ℝ) * ‖d‖)
    (x : effective_domain (separableSum g)) :
    let x' : (j : ι) → Ei j := x
    let xPlus := block_coordinate_update x' i (hproblem.prox_point M i x' - x' i)
    (f + separableSum g) x' - (f + separableSum g) xPlus ≥
      ((((1 : ℝ) / (2 * (M : ℝ))) *
          ‖hproblem.gradient_mapping M i x'‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    let x' : (j : ι) → Ei j := x
    let xiPlus := hproblem.prox_point M i x'
    let xPlus := block_coordinate_update x' i (xiPlus - x' i)
    have hx :
        x' ∈ interior (effective_domain f) :=
      hproblem.mem_interior_effective_domain_of_mem_g_effective_domain x.2
    have hxPlus_eff :
        xPlus ∈ effective_domain (separableSum g) := by
      -- The one-block prox update preserves the effective domain of the block-separable penalty.
      simpa [x', xiPlus, xPlus] using
        hproblem.block_coordinate_update_prox_point_mem_effective_domain M x i
    have hxPlus :
        xPlus ∈ interior (effective_domain f) :=
      hproblem.mem_interior_effective_domain_of_mem_g_effective_domain hxPlus_eff
    have hdescent :
        (f xPlus).toReal ≤
          (f x').toReal + inner ℝ (block_gradient i x') (xiPlus - x' i) +
            ((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) := by
      -- The slice descent lemma gives the quadratic upper model along the chosen block update.
      simpa [x', xiPlus, xPlus, block_coordinate_update] using
        block_coordinate_descent_lemma_of_slice_smooth
          f
          block_gradient
          (PosReal.toNNReal M)
          i
          (blockCoordinateSliceDomainConvexOfConvexEffectiveDomain
            (f := f)
            (i := i)
            hf_effective_domain_convex)
          (blockCoordinateSliceIsLSmoothOnOfBlockLipschitz
            (hproblem := hproblem)
            (i := i)
            (M := M)
            (x := x')
            h_block_gradient_lipschitz)
          (hproblem.block_partial_gradient_hasGradientAt i hx)
          hx
          hxPlus
    have hprox :
        inner ℝ (block_gradient i x') (xiPlus - x' i) ≤
          -(M : ℝ) * ‖xiPlus - x' i‖ ^ (2 : ℕ) +
            (g i (x' i)).toReal - (g i xiPlus).toReal := by
      -- Proximal optimality contributes the block-penalty gap and the negative quadratic term.
      simpa [x', xiPlus] using hproblem.proxPointLinearTermLeToReal i M x
    have hreal_active :
        ((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) +
            (f xPlus).toReal + (g i xiPlus).toReal ≤
          (f x').toReal + (g i (x' i)).toReal := by
      linarith
    have hbridge :
        ((((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) : ℝ) : EReal) + (f + separableSum g) xPlus ≤
          (f + separableSum g) x' := by
      -- Convert the real active-block inequality into the corresponding `EReal` objective bound.
      simpa [x', xiPlus, xPlus] using
        hproblem.fullObjectiveSufficientDecreaseOfActiveRealInequality
          (i := i)
          (x := x')
          (yi := xiPlus)
          (c := ((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ))
          x.2
          hxPlus_eff
          hx
          hxPlus
          hreal_active
    have hF_xPlus_ne_bot : (f + separableSum g) xPlus ≠ ⊥ := by
      have hsum_ne_bot : separableSum g xPlus ≠ ⊥ :=
        (separableSum_proper g (hf_proper := hproblem.block_g_proper)).ne_bot xPlus
      rw [Pi.add_apply, EReal.add_ne_bot_iff]
      exact ⟨hproblem.f_ne_bot xPlus, hsum_ne_bot⟩
    have hF_xPlus_ne_top : (f + separableSum g) xPlus ≠ ⊤ := by
      rw [Pi.add_apply]
      exact
        EReal.add_ne_top
          (mem_effective_domain.mp (interior_subset hxPlus)).ne
          (mem_effective_domain.mp hxPlus_eff).ne
    have hstep_decrease :
        ((((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
          (f + separableSum g) x' - (f + separableSum g) xPlus := by
      exact
        (EReal.le_sub_iff_add_le (Or.inl hF_xPlus_ne_bot) (Or.inl hF_xPlus_ne_top)).2
          hbridge
    have hcoeff :
        ((((1 : ℝ) / (2 * (M : ℝ))) * ‖hproblem.gradient_mapping M i x'‖ ^ (2 : ℕ) : ℝ) : EReal) =
          ((((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      have hcoeff_real :
          (((1 : ℝ) / (2 * (M : ℝ))) * ‖hproblem.gradient_mapping M i x'‖ ^ (2 : ℕ) : ℝ) =
            (((M : ℝ) / 2) * ‖xiPlus - x' i‖ ^ (2 : ℕ) : ℝ) := by
        have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt M.2
        have hGdef :
            hproblem.gradient_mapping M i x' = (M : ℝ) • (x' i - xiPlus) := by
          have hgrad := hproblem.gradient_mapping_def M x' i
          dsimp [xiPlus] at hgrad
          exact hgrad
        rw [hGdef]
        rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ (M : ℝ) by exact le_of_lt M.2),
          norm_sub_rev, pow_two, pow_two]
        field_simp [hM_ne]
      simpa using congrArg (fun r : ℝ ↦ (r : EReal)) hcoeff_real
    rw [← hcoeff] at hstep_decrease
    simpa [x', xPlus, xiPlus] using hstep_decrease

end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

variable [Fintype ι]
variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : ι) → PosReal}

/-- The admissible one-block slice domain is convex under block proximal-gradient assumptions. -/
theorem block_coordinate_slice_domain_convex
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (i : ι) {x : (j : ι) → Ei j} :
    Convex ℝ {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)} :=
  IsBlockProximalGradientProblem.blockCoordinateSliceDomainConvexOfConvexEffectiveDomain
    i hproblem.f_effective_domain_convex

/-- Under block proximal-gradient assumptions, the one-block update satisfies the quadratic
upper model with the corresponding block Lipschitz constant `L_i`. -/
theorem block_coordinate_descent_lemma
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (j : ι) → Ei j} {d : Ei i}
    (hx : x ∈ interior (effective_domain f))
    (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
    (f (block_coordinate_update x i d)).toReal ≤
      (f x).toReal + inner ℝ (block_gradient i x) d + ((Li i : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
  let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
    hproblem.toIsBlockProximalGradientProblem
  have hsmooth :
      is_l_smooth_on
        (block_coordinate_slice f x i)
        {d : Ei i | block_coordinate_update x i d ∈ interior (effective_domain f)}
        (PosReal.toNNReal (Li i)) :=
    hcore.block_coordinate_slice_is_l_smooth_on i
  have hgrad : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0 :=
    hcore.block_partial_gradient_hasGradientAt i hx
  exact
    block_coordinate_descent_lemma_of_slice_smooth
      f
      block_gradient
      (PosReal.toNNReal (Li i))
      i
      (hproblem.block_coordinate_slice_domain_convex i)
      hsmooth
      hgrad
      hx
      hxd

/-- Under the block proximal-gradient assumptions, updating the selected block at its Lipschitz
constant `Li i` decreases the composite objective by at least `(1 / (2 * Li i))` times the
squared norm of the corresponding block gradient mapping. -/
theorem block_partial_gradient_sufficient_decrease
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (i : ι) [ProperSpace (Ei i)] (x : effective_domain (separableSum g)) :
    let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
      hproblem.toIsBlockProximalGradientProblem;
    let x' : (j : ι) → Ei j := x
    let xPlus := block_coordinate_update x' i (hcore.prox_point (Li i) i x' - x' i)
    (f + separableSum g) x' - (f + separableSum g) xPlus ≥
      ((((1 : ℝ) / (2 * (Li i : ℝ))) *
          ‖hcore.gradient_mapping (Li i) i x'‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
    hproblem.toIsBlockProximalGradientProblem
  -- Specialize the owner theorem above to the standing block-Lipschitz constant `L_i`.
  simpa [hcore] using
    IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz
      (hproblem := hcore)
      (hf_effective_domain_convex := hproblem.f_effective_domain_convex)
      (i := i)
      (M := Li i)
      (h_block_gradient_lipschitz := fun x d hx hxd ↦
        by simpa using hproblem.block_partial_gradient_lipschitz i hx hxd)
      x

open scoped BlockUpdate in
/-- Under the block proximal-gradient assumptions, let `x` lie in the effective domain of
the separable regularizer and let `xPlus` update block `i` to its proximal-gradient point
at the block Lipschitz constant `Li i`. The composite objective decreases by at least
`(Li i : ℝ) / 2` times the squared norm of the full displacement `x - xPlus`. -/
theorem block_partial_gradient_sufficient_decrease_step_norm
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (i : ι) [ProperSpace (Ei i)] (x : effective_domain (separableSum g)) :
    let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
      hproblem.toIsBlockProximalGradientProblem;
    let xPlus :=
      block_coordinate_update x.1 i (hcore.prox_point (Li i) i x.1 - x.1 i);
    (f + separableSum g) x.1 - (f + separableSum g) xPlus ≥
      ((((Li i : ℝ) / 2) * ‖x.1 - xPlus‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
    hproblem.toIsBlockProximalGradientProblem
  let x' : (j : ι) → Ei j := x
  let xPlus := block_coordinate_update x' i (hcore.prox_point (Li i) i x' - x' i)
  have hdecrease :
      (f + separableSum g) x' - (f + separableSum g) xPlus ≥
        ((((1 : ℝ) / (2 * (Li i : ℝ))) *
            ‖hcore.gradient_mapping (Li i) i x'‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    simpa [hcore, x', xPlus] using hproblem.block_partial_gradient_sufficient_decrease i x
  have hdecrease' :
      (f + separableSum g) x' - (f + separableSum g) xPlus ≥
        ((((1 : ℝ) / (2 * (Li i : ℝ))) *
            ‖(Li i : ℝ) • (x' i - hcore.prox_point (Li i) i x')‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    simpa only [IsBlockProximalGradientProblem.gradient_mapping_def] using hdecrease
  have hstep :
      x' - xPlus = 𝒰[i] (x' i - hcore.prox_point (Li i) i x') := by
    classical
    ext j
    by_cases hj : j = i
    · subst j
      simp [xPlus, block_coordinate_update_apply_same]
    · simp [xPlus, block_coordinate_update_apply_ne, hj]
  have hnorm :
      ‖x' - xPlus‖ = ‖x' i - hcore.prox_point (Li i) i x'‖ := by
    classical
    rw [hstep]
    have hsingle :
        ‖Pi.single i (x' i - hcore.prox_point (Li i) i x')‖ =
          ‖x' i - hcore.prox_point (Li i) i x'‖ := by
      simpa using (Pi.norm_single (x' i - hcore.prox_point (Li i) i x'))
    simpa using hsingle
  have hcoeff :
      (((1 : ℝ) / (2 * (Li i : ℝ))) *
          ‖(Li i : ℝ) • (x' i - hcore.prox_point (Li i) i x')‖ ^ (2 : ℕ) : ℝ) =
        (((Li i : ℝ) / 2) * ‖x' - xPlus‖ ^ (2 : ℕ) : ℝ) := by
    have hLi_ne : (Li i : ℝ) ≠ 0 := ne_of_gt (Li i).2
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ (Li i : ℝ) by exact le_of_lt (Li i).2), hnorm]
    field_simp [hLi_ne]
  have hcoeffE :
      (((((1 : ℝ) / (2 * (Li i : ℝ))) *
            ‖(Li i : ℝ) • (x' i - hcore.prox_point (Li i) i x')‖ ^ (2 : ℕ) : ℝ)) : EReal) =
        ((((Li i : ℝ) / 2) * ‖x' - xPlus‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    congrArg (fun r : ℝ ↦ (r : EReal)) hcoeff
  rw [hcoeffE] at hdecrease'
  simpa [hcore, x', xPlus] using hdecrease'

end BlockProximalGradientAssumptions

end

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

omit [∀ i, ProperSpace (Ei i)] in
/-- The raw product sup norm is bounded by the canonical `PiLp` `L²`
norm after transporting along `toPiLp`. -/
private lemma BlockProximalGradientAssumptions.raw_norm_le_l2
    (v : (i : Fin p) → Ei i) :
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖v‖ ≤ ‖toPiLp v‖ := by
  intro toPiLp
  -- Rewrite the raw product norm as the finite supremum of the coordinate norms.
  suffices hnn : ‖v‖₊ ≤ ‖toPiLp v‖₊ by
    exact_mod_cast hnn
  rw [Pi.nnnorm_def]
  refine Finset.sup_le ?_
  intro i hi
  have hi_norm :
      ‖v i‖ ≤ ‖toPiLp v‖ := by
    simpa [toPiLp, PiLp.coe_symm_continuousLinearEquiv] using
      (PiLp.norm_apply_le (toPiLp v) i)
  exact_mod_cast hi_norm

/-- Restricting the ambient Fréchet derivative of `x ↦ (f x).toReal` to
the `j`-th singleton block direction recovers the dual map of the block gradient. -/
lemma fderiv_comp_single_eq_block_toDual
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (j : Fin p)
    (x : (i : Fin p) → Ei i)
    (hx : x ∈ interior (effective_domain f)) :
    (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) x).comp
        (@ContinuousLinearMap.single ℝ _ (Fin p) Ei _ _ _ (Classical.decEq _) j) =
      InnerProductSpace.toDualMap ℝ (Ei j) (block_gradient j x) := by
  let single := @ContinuousLinearMap.single ℝ _ (Fin p) Ei _ _ _ (Classical.decEq _) j
  have hupdate : HasFDerivAt (block_coordinate_update x j) single 0 := by
    change HasFDerivAt (fun d : Ei j ↦ x + single d) single 0
    exact single.hasFDerivAt.const_add x
  have hdiff : DifferentiableAt ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) x :=
    (hproblem.f_toReal_differentiableOn_interior_effective_domain x hx).differentiableAt
      (isOpen_interior.mem_nhds hx)
  have hbase : block_coordinate_update x j 0 = x := by
    change x + single 0 = x
    simp
  have hambient :
      HasFDerivAt (fun y : (i : Fin p) → Ei i ↦ (f y).toReal)
        (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) x)
        (block_coordinate_update x j 0) := by
    rw [hbase]
    exact hdiff.hasFDerivAt
  have hslice := hproblem.toIsBlockProximalGradientProblem.block_partial_gradient_spec j hx
  exact (hambient.comp 0 hupdate).unique hslice

/-- On the interior of the smooth term's effective domain, the ambient Fréchet derivative
in a direction is the sum of the inner products of its block gradients with that direction's
coordinates. -/
lemma cbpg_fderiv_apply_eq_sum_block_pairings
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    {x d : (i : Fin p) → Ei i} (hx : x ∈ interior (effective_domain f)) :
    (fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) x) d =
      ∑ i, inner ℝ (block_gradient i x) (d i) := by
  let D := fderiv ℝ (fun y : (i : Fin p) → Ei i ↦ (f y).toReal) x
  let single := @Pi.single (Fin p) Ei (fun _ ↦ inferInstance) (Classical.decEq _)
  have hcoord (j : Fin p) : D (single j (d j)) = inner ℝ (block_gradient j x) (d j) := by
    have hcomp := fderiv_comp_single_eq_block_toDual hproblem j x hx
    exact congrArg (fun A : Ei j →L[ℝ] ℝ ↦ A (d j)) hcomp
  have hsplit : (∑ i, single i (d i)) = d :=
    @Finset.univ_sum_single (Fin p) (Classical.decEq _) Ei _ _ d
  change D d = _
  calc
    D d = D (∑ i, single i (d i)) := congrArg (fun z ↦ D z) hsplit.symm
    _ = ∑ i, D (single i (d i)) := map_sum D _ _
    _ = ∑ i, inner ℝ (block_gradient i x) (d i) := Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- On `interior (effective_domain f)`, each block gradient is
`Lf`-Lipschitz with respect to the canonical block `L²` norm transported by `toPiLp`. -/
lemma cbpg_block_gradient_difference_le_lf_mul_toPiLp_norm
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (j : Fin p)
    (x y : (i : Fin p) → Ei i)
    (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ interior (effective_domain f)) :
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖block_gradient j x - block_gradient j y‖ ≤
      (Lf : ℝ) * ‖toPiLp x - toPiLp y‖ := by
  intro toPiLp
  let single := @ContinuousLinearMap.single ℝ _ (Fin p) Ei _ _ _ (Classical.decEq _) j
  have hambient :
      ‖fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
          fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y‖ ≤
        (Lf : ℝ) * ‖x - y‖ := by
    exact (is_l_smooth_on_iff.mp hproblem.f_toReal_smooth_on_interior_effective_domain).2 x hx y hy
  have hcoord :
      ‖block_gradient j x - block_gradient j y‖ ≤
        ‖fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
            fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y‖ := by
    have hcomp :
        ‖((fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
              fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y).comp single)‖ ≤
          ‖fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
              fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y‖ := by
      calc
        ‖((fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
              fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y).comp single)‖ ≤
            ‖fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
                fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y‖ *
              ‖single‖ := by
          exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
              fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y‖ := by
          have hsingle_norm :
              ‖single‖ ≤ (1 : ℝ) :=
            @ContinuousLinearMap.norm_single_le_one (Fin p) _ (Classical.decEq _) ℝ _ Ei _ _ j
          nlinarith [norm_nonneg
            (fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
              fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y)]
    have hdual :
        ((fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) x -
            fderiv ℝ (fun z : (i : Fin p) → Ei i ↦ (f z).toReal) y).comp single) =
          InnerProductSpace.toDualMap ℝ (Ei j) (block_gradient j x - block_gradient j y) := by
      ext d
      simp [single, fderiv_comp_single_eq_block_toDual hproblem j x hx,
        fderiv_comp_single_eq_block_toDual hproblem j y hy,
        InnerProductSpace.toDualMap_apply_apply]
    have hnorm :
        ‖InnerProductSpace.toDualMap ℝ (Ei j) (block_gradient j x - block_gradient j y)‖ =
          ‖block_gradient j x - block_gradient j y‖ := by
      simpa using!
        (InnerProductSpace.toDual ℝ (Ei j)).norm_map
          (block_gradient j x - block_gradient j y)
    rw [← hnorm, ← hdual]
    exact hcomp
  have hraw :
      ‖x - y‖ ≤ ‖toPiLp x - toPiLp y‖ := by
    -- Compare the raw ambient norm with the canonical `PiLp` norm only once at the end.
    simpa [toPiLp, map_sub] using BlockProximalGradientAssumptions.raw_norm_le_l2 (v := x - y)
  have hLf_nonneg : 0 ≤ (Lf : ℝ) := by
    exact_mod_cast Lf.2
  exact hcoord.trans <|
    hambient.trans <|
      mul_le_mul_of_nonneg_left hraw hLf_nonneg

/-- If two points agree in the active block `j`, then the corresponding
same-stepsize partial gradient mappings differ by at most the block-gradient drift. -/
lemma BlockProximalGradientAssumptions.mapping_dist_le_of_eq_coord
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (M : PosReal) (j : Fin p)
    (x y : (i : Fin p) → Ei i)
    (hxy : x j = y j) :
    let hcore := hproblem.toIsBlockProximalGradientProblem
    ‖hcore.gradient_mapping M j x - hcore.gradient_mapping M j y‖ ≤
      ‖block_gradient j x - block_gradient j y‖ := by
  intro hcore
  let zx : Ei j := x j - (1 / (M : ℝ)) • block_gradient j x
  let zy : Ei j := y j - (1 / (M : ℝ)) • block_gradient j y
  let ux : Ei j := hproblem.toIsBlockProximalGradientProblem.prox_point M j x
  let uy : Ei j := hproblem.toIsBlockProximalGradientProblem.prox_point M j y
  have hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g j)
      (hproblem.block_g_proper j)
      (hproblem.block_g_closed j)
      (hproblem.block_g_convex j)
      (1 / M)
  have hprox_x :
      prox[((((1 / M : PosReal) : EReal) • g j))] zx = {ux} := by
    -- The owner-level prox point at `x` is the singleton proximal point of the frozen block model.
    simpa [zx, ux] using
      hcore.prox_point_eq_singleton M j x
  have hprox_y :
      prox[((((1 / M : PosReal) : EReal) • g j))] zy = {uy} := by
    -- The same singleton description holds for the frozen block model based at `y`.
    simpa [zy, uy] using
      hcore.prox_point_eq_singleton M j y
  have hprox_nonexp :
      ‖ux - uy‖ ≤ ‖zx - zy‖ := by
    -- Apply proximal nonexpansiveness to the common scaled block penalty.
    exact
      prox_eq_singleton_nonexpansive
        (f := (((1 / M : PosReal) : EReal) • g j))
        zx
        zy
        ux
        uy
        hscaled.1
        hscaled.2.1
        hscaled.2.2
        hprox_x
        hprox_y
  have hgrad_map :
      hcore.gradient_mapping M j x - hcore.gradient_mapping M j y = (M : ℝ) • (uy - ux) := by
    -- Expand both residuals and cancel the shared block value `x j = y j`.
    calc
      hcore.gradient_mapping M j x - hcore.gradient_mapping M j y =
          (M : ℝ) • (x j - ux) - (M : ℝ) • (y j - uy) := by
        rw [hproblem.toIsBlockProximalGradientProblem.gradient_mapping_def M x j,
          hproblem.toIsBlockProximalGradientProblem.gradient_mapping_def M y j]
      _ = (M : ℝ) • ((x j - ux) - (y j - uy)) := by
        rw [← smul_sub]
      _ = (M : ℝ) • (uy - ux) := by
        rw [hxy]
        congr 1
        abel_nf
  have hz :
      zx - zy = -((1 / (M : ℝ)) • (block_gradient j x - block_gradient j y)) := by
    -- The forward points differ only through the block-gradient drift because the active block
    -- coordinate is shared.
    dsimp [zx, zy]
    rw [hxy]
    rw [smul_sub]
    abel_nf
  have hM_nonneg : 0 ≤ (M : ℝ) := le_of_lt M.2
  have hMinv_nonneg : 0 ≤ (1 / (M : ℝ)) := by positivity
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt M.2
  calc
    ‖hcore.gradient_mapping M j x - hcore.gradient_mapping M j y‖ = ‖(M : ℝ) • (uy - ux)‖ := by
      rw [hgrad_map]
    _ = (M : ℝ) * ‖uy - ux‖ := by
      rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
    _ = (M : ℝ) * ‖ux - uy‖ := by
      rw [norm_sub_rev]
    _ ≤ (M : ℝ) * ‖zx - zy‖ := by
      exact mul_le_mul_of_nonneg_left hprox_nonexp hM_nonneg
    _ = (M : ℝ) * ((1 / (M : ℝ)) * ‖block_gradient j x - block_gradient j y‖) := by
      rw [hz, norm_neg, norm_smul, Real.norm_of_nonneg hMinv_nonneg]
    _ = ‖block_gradient j x - block_gradient j y‖ := by
      field_simp [hM_ne]

/-- For a positive parameter M and two points in the interior of the smooth effective
domain, the difference of the coordinate i block residuals is bounded by 2 M + Lf times the
distance between the two points in the transported ℓ² norm. -/
lemma cbpg_partial_gradient_mapping_difference_le_textbook_rhs
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (M : PosReal) (i : Fin p)
    {x y : (j : Fin p) → Ei j}
    (hx : x ∈ interior (effective_domain f))
    (hy : y ∈ interior (effective_domain f)) :
    let core := hproblem.toIsBlockProximalGradientProblem
    let toPiLp := (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm
    ‖core.gradient_mapping M i x - core.gradient_mapping M i y‖ ≤
      (((2 : ℝ) * (M : ℝ)) + (Lf : ℝ)) * ‖toPiLp x - toPiLp y‖ := by
  intro core toPiLp
  let zx : Ei i := x i - (1 / (M : ℝ)) • block_gradient i x
  let zy : Ei i := y i - (1 / (M : ℝ)) • block_gradient i y
  let ux : Ei i := IsBlockProximalGradientProblem.prox_point core M i x
  let uy : Ei i := IsBlockProximalGradientProblem.prox_point core M i y
  have hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g i)
      (hproblem.block_g_proper i)
      (hproblem.block_g_closed i)
      (hproblem.block_g_convex i)
      (1 / M)
  have hprox_x :
      prox[((((1 / M : PosReal) : EReal) • g i))] zx = {ux} := by
    -- Expand the owner-level prox point at `x` back to the singleton prox set.
    simpa [zx, ux] using
      IsBlockProximalGradientProblem.prox_point_eq_singleton core M i x
  have hprox_y :
      prox[((((1 / M : PosReal) : EReal) • g i))] zy = {uy} := by
    -- The same singleton prox description holds at `y`.
    simpa [zy, uy] using
      IsBlockProximalGradientProblem.prox_point_eq_singleton core M i y
  have hprox_nonexp :
      ‖ux - uy‖ ≤ ‖zx - zy‖ := by
    -- Proximal nonexpansiveness controls the prox-point drift by the forward-point drift.
    exact
      prox_eq_singleton_nonexpansive
        (f := ((((1 / M : PosReal) : EReal) • g i)))
        zx
        zy
        ux
        uy
        hscaled.1
        hscaled.2.1
        hscaled.2.2
        hprox_x
        hprox_y
  have hcoord :
      ‖x i - y i‖ ≤ ‖toPiLp x - toPiLp y‖ := by
    -- Each block coordinate is dominated by the transported `PiLp` norm.
    simpa [toPiLp, map_sub, PiLp.coe_symm_continuousLinearEquiv] using
      (PiLp.norm_apply_le (toPiLp x - toPiLp y) i)
  have hblock :
      ‖block_gradient i x - block_gradient i y‖ ≤
        (Lf : ℝ) * ‖toPiLp x - toPiLp y‖ :=
    cbpg_block_gradient_difference_le_lf_mul_toPiLp_norm
      hproblem
      i
      x
      y
      hx
      hy
  have hforward :
      ‖zx - zy‖ ≤
        ‖x i - y i‖ + (1 / (M : ℝ)) * ‖block_gradient i x - block_gradient i y‖ := by
    have hrepr :
        zx - zy =
          (x i - y i) -
            (1 / (M : ℝ)) • (block_gradient i x - block_gradient i y) := by
      dsimp [zx, zy]
      rw [smul_sub]
      abel
    rw [hrepr]
    calc
      ‖(x i - y i) - (1 / (M : ℝ)) • (block_gradient i x - block_gradient i y)‖
          ≤ ‖x i - y i‖ + ‖(1 / (M : ℝ)) • (block_gradient i x - block_gradient i y)‖ := by
            exact norm_sub_le _ _
      _ = ‖x i - y i‖ + (1 / (M : ℝ)) * ‖block_gradient i x - block_gradient i y‖ := by
            have hMinv_nonneg : 0 ≤ (1 / (M : ℝ)) := by
              exact le_of_lt (one_div_pos.mpr M.2)
            rw [norm_smul, Real.norm_of_nonneg hMinv_nonneg]
  have hgrad_map :
      core.gradient_mapping M i x - core.gradient_mapping M i y =
        (M : ℝ) • ((x i - y i) - (ux - uy)) := by
    -- Rewrite both residuals by their defining prox-point formulas and collect terms.
    calc
      core.gradient_mapping M i x - core.gradient_mapping M i y =
          (M : ℝ) • (x i - ux) - (M : ℝ) • (y i - uy) := by
        rw [IsBlockProximalGradientProblem.gradient_mapping_def core M x i,
          IsBlockProximalGradientProblem.gradient_mapping_def core M y i]
      _ = (M : ℝ) • ((x i - ux) - (y i - uy)) := by
        rw [← smul_sub]
      _ = (M : ℝ) • ((x i - y i) - (ux - uy)) := by
        congr 1
        abel
  have hM_nonneg : 0 ≤ (M : ℝ) := le_of_lt M.2
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt M.2
  have hfirst :
      ‖core.gradient_mapping M i x - core.gradient_mapping M i y‖ ≤
        (M : ℝ) * (‖x i - y i‖ + ‖ux - uy‖) := by
    calc
      ‖core.gradient_mapping M i x - core.gradient_mapping M i y‖ =
          ‖(M : ℝ) • ((x i - y i) - (ux - uy))‖ := by
        rw [hgrad_map]
      _ = (M : ℝ) * ‖(x i - y i) - (ux - uy)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
      _ ≤ (M : ℝ) * (‖x i - y i‖ + ‖ux - uy‖) := by
        gcongr
        exact norm_sub_le _ _
  have hsecond :
      ‖core.gradient_mapping M i x - core.gradient_mapping M i y‖ ≤
        (M : ℝ) *
          (‖x i - y i‖ +
            (‖x i - y i‖ + (1 / (M : ℝ)) * ‖block_gradient i x - block_gradient i y‖)) := by
    refine hfirst.trans ?_
    gcongr
    exact hprox_nonexp.trans hforward
  calc
    ‖core.gradient_mapping M i x - core.gradient_mapping M i y‖ ≤
        (M : ℝ) *
          (‖x i - y i‖ +
            (‖x i - y i‖ + (1 / (M : ℝ)) * ‖block_gradient i x - block_gradient i y‖)) := hsecond
    _ = ((2 : ℝ) * (M : ℝ)) * ‖x i - y i‖ + ‖block_gradient i x - block_gradient i y‖ := by
      field_simp [hM_ne]
      ring
    _ ≤ ((2 : ℝ) * (M : ℝ)) * ‖toPiLp x - toPiLp y‖ + (Lf : ℝ) * ‖toPiLp x - toPiLp y‖ := by
      gcongr
    _ = (((2 : ℝ) * (M : ℝ)) + (Lf : ℝ)) * ‖toPiLp x - toPiLp y‖ := by
      ring

end
