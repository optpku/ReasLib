/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Hessian.Coordinate
public import ReasLib.Analysis.Convex.Deriv
public import ReasLib.Analysis.Convex.Hessian.Operator

public import ReasLib.Analysis.Calculus.LineMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.GradientMonotonicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Second-order convexity tests

A twice continuously differentiable function on an open convex set is convex
exactly when its Hessian is positive semidefinite throughout the set. The module
gives operator and coordinate-matrix versions of this test, and proves positive
semidefiniteness of the bilinear Hessian for globally convex functions. Positive
curvature in every nonzero direction gives strict gradient monotonicity and
strict convexity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 4.
* Amir Beck, *First-Order Methods in Optimization*, Chapter 5.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 2.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*, Section 1.3.
-/

@[expose] public section

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bilinear Hessian of a convex twice continuously differentiable real-valued function on a
real inner product space is positive semidefinite at every point. -/
lemma ConvexOn.bilinearIteratedFDerivTwo_isPosSemidef
    {f : E → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : E) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  have hsymm : (bilinearIteratedFDerivTwo ℝ f x).IsSymm := by
    refine ⟨fun v w ↦ ?_⟩
    simpa [bilinearIteratedFDerivTwo] using
      (hf.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞))).eq v w
  refine ⟨hsymm, ?_⟩
  refine ⟨fun v ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ f (AffineMap.lineMap (x - v) (x + v) t)
  have hφ : ContDiff ℝ 2 φ := by
    simpa [φ, AffineMap.lineMap_apply_module'] using
      (show ContDiff ℝ 2 (fun t : ℝ ↦ f (t • ((x + v) - (x - v)) + (x - v))) from by
        fun_prop)
  have hconvexφ : ConvexOn ℝ Set.univ φ := by
    simpa [φ] using! hconvex.comp_affineMap (AffineMap.lineMap (x - v) (x + v))
  have hmono : Monotone (deriv φ) := by
    simpa using
      (hconvexφ.monotoneOn_deriv fun t ht ↦ (hφ.differentiable (by norm_num)) t)
  have hsecondNonneg : 0 ≤ iteratedDeriv 2 φ (1 / 2 : ℝ) := by
    have hderivNonneg : 0 ≤ deriv (deriv φ) (1 / 2 : ℝ) := by
      exact ((hφ.differentiable_deriv_two (1 / 2 : ℝ)).hasDerivAt).nonneg_of_monotone hmono
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hderivNonneg
  have hscaled :
      0 ≤ 4 * bilinearIteratedFDerivTwo ℝ f x v v := by
    rw [← hf.iteratedDeriv_two_comp_centered_lineMap x v]
    simpa [φ] using hsecondNonneg
  nlinarith

/-- The bilinear Hessian of a convex twice continuously differentiable function on real Euclidean
space is positive semidefinite at every point. -/
lemma hessianBilinear_isPosSemidef
    {f : (EuclideanSpace ℝ (Fin n)) → ℝ} (hconvex : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f) (x : (EuclideanSpace ℝ (Fin n))) :
    (bilinearIteratedFDerivTwo ℝ f x).IsPosSemidef := by
  exact hconvex.bilinearIteratedFDerivTwo_isPosSemidef hf x

section

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A C² function on an open convex set C has a strictly monotone gradient on C if its
Hessian quadratic form is strictly positive on every nonzero direction at each point of C. -/
lemma gradientStrictMonotoneOn_of_hessian_inner_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    GradientStrictMonotoneOn J C := by
  rw [gradientStrictMonotoneOn_iff]
  intro f₁ f₂ hf₁ hf₂ hf₁₂
  let g : ℝ → ℝ := fun t ↦ inner ℝ (gradient J (AffineMap.lineMap f₂ f₁ t)) (f₁ - f₂)
  have hgCont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    -- The segment-gradient remains differentiable all along the closed interval.
    exact (hasDerivAt_inner_gradient_lineMap J
      (hJ.contDiffAt (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ ht)))).continuousAt.continuousWithinAt
  have hdir : f₁ - f₂ ≠ 0 := sub_ne_zero.mpr hf₁₂
  have hgStrict : StrictMonoOn g (Set.Icc (0 : ℝ) 1) := by
    -- Strict positivity of the Hessian quadratic form gives strict growth of the segment-gradient.
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦
      inner ℝ (hessian J (AffineMap.lineMap f₂ f₁ t) (f₁ - f₂)) (f₁ - f₂))
      (convex_Icc (0 : ℝ) 1) hgCont
      ?_ ?_
    · intro t ht
      exact (hasDerivAt_inner_gradient_lineMap J
        (hJ.contDiffAt
          (hOpen.mem_nhds (hC.lineMap_mem hf₂ hf₁ (interior_subset ht))))).hasDerivWithinAt
    · intro t ht
      exact hHess _ (hC.lineMap_mem hf₂ hf₁ (interior_subset ht)) (f₁ - f₂) hdir
  have h01 : g 0 < g 1 := hgStrict (by simp) (by simp) zero_lt_one
  -- Evaluate the strict monotonicity inequality at the segment endpoints.
  simpa [g, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, inner_sub_left, sub_pos]
    using h01

/-- A C² function J on an open convex set C is convex on C if and only if its Hessian
is positive semidefinite at every point of C. -/
theorem convexOn_iff_hessian_isPositive (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C) :
    ConvexOn ℝ C J ↔ ∀ f ∈ C, (hessian J f).IsPositive := by
  exact Hessian.convexOn_iff_hessian_isPositive hOpen hC hJ

/-- A C² function J on an open convex set C is convex on C if and only if its Hessian
is positive semidefinite at every interior point of C. -/
theorem convexOn_iff_hessian_isPositiveOnInterior (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C) :
    ConvexOn ℝ C J ↔ ∀ f ∈ interior C, (hessian J f).IsPositive := by
  simpa [hOpen.interior_eq] using convexOn_iff_hessian_isPositive J hC hOpen hJ

/-- A C² function J on an open convex set C is strictly convex on C if its Hessian
quadratic form is strictly positive on every nonzero direction at each point of C. -/
theorem strictConvexOn_of_hessian_inner_pos (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    StrictConvexOn ℝ C J := by
  have hDiff : ∀ x ∈ C, DifferentiableAt ℝ J x := by
    intro x hx
    -- The `C²` hypothesis supplies pointwise Fréchet differentiability.
    exact (hJ.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by norm_num)
  -- Strict positivity of the Hessian makes the gradient strictly monotone, hence `J` strictly
  -- convex by the gradient criterion.
  exact (strictConvexOn_iff_gradientStrictMonotoneOn J hC hDiff).2
    (gradientStrictMonotoneOn_of_hessian_inner_pos J hC hOpen hJ hHess)

/-- A C² function J on an open convex set C is strictly convex on C if its Hessian
quadratic form is strictly positive on every nonzero direction at each interior point of C. -/
theorem strictConvexOn_of_hessian_inner_posOnInterior (J : H → ℝ) {C : Set H}
    (hC : Convex ℝ C) (hOpen : IsOpen C) (hJ : ContDiffOn ℝ 2 J C)
    (hHess : ∀ f ∈ interior C, ∀ v : H, v ≠ 0 → 0 < inner ℝ (hessian J f v) v) :
    StrictConvexOn ℝ C J := by
  apply strictConvexOn_of_hessian_inner_pos J hC hOpen hJ
  intro f hf v hv
  exact hHess f (by simpa [hOpen.interior_eq] using hf) v hv

end

section

open scoped Matrix Topology

/-- Convexity of a function on `C` implies convexity of its restriction
to any line segment in `C`. -/
private lemma convexOn_line_restrict {n : Nat} {C : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hconv : ConvexOn ℝ C f) {y z : Fin n → ℝ} {a b : ℝ}
    (hmem : ∀ t ∈ Set.Ioo a b, y + t • z ∈ C) :
    ConvexOn ℝ (Set.Ioo a b) (fun t : ℝ => f (y + t • z)) := by
  refine ⟨convex_Ioo a b, ?_⟩
  intro t ht u hu α β hα hβ hsum
  have htC : y + t • z ∈ C := hmem t ht
  have huC : y + u • z ∈ C := hmem u hu
  have hineq := hconv.2 htC huC hα hβ hsum
  have hcombo :
      α • (y + t • z) + β • (y + u • z) = y + (α * t + β * u) • z := by
    ext i
    calc
      (α • (y + t • z) + β • (y + u • z)) i =
          α * (y i + t * z i) + β * (y i + u * z i) := by
            simp [smul_add, smul_smul, mul_add, mul_assoc]
      _ = (α + β) * y i + (α * t + β * u) * z i := by ring
      _ = y i + (α * t + β * u) * z i := by simp [hsum]
      _ = (y + (α • t + β • u) • z) i := by
            simp [smul_eq_mul]
  have hineq' := hineq
  rw [hcombo] at hineq'
  simpa [smul_eq_mul] using hineq'

/-- Convexity implies positive semidefiniteness of the Hessian. -/
lemma hessian_posSemidef_of_convexOn {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C) (hconv : ConvexOn ℝ C f) :
    ∀ x ∈ C, Matrix.PosSemidef (hessianMatrix f x) := by
  intro x hx
  have hsymm : (hessianMatrix f x).IsHermitian :=
    hessian_symm (hopen := hopen) (hcont := hcont) hx
  refine (Matrix.posSemidef_iff_dotProduct_mulVec (M := hessianMatrix f x)).2 ?_
  refine ⟨hsymm, ?_⟩
  intro z
  rcases exists_line_interval_subset (hopen := hopen) (x := x) (z := z) hx with ⟨ε, εpos, hmem⟩
  have hcont_line :
      ContDiffOn ℝ 2 (fun t : ℝ => f (x + t • z)) (Set.Ioo (-ε) ε) :=
    contDiffOn_line_restrict (hcont := hcont) (y := x) (z := z) (a := -ε) (b := ε) hmem
  have hconv_line :
      ConvexOn ℝ (Set.Ioo (-ε) ε) (fun t : ℝ => f (x + t • z)) :=
    convexOn_line_restrict (hconv := hconv) (y := x) (z := z) (a := -ε) (b := ε) hmem
  have hderiv2 :
      ∀ t ∈ Set.Ioo (-ε) ε,
        0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) t :=
    (convexOn_interval_iff_second_deriv_nonneg
      (f := fun t : ℝ => f (x + t • z)) (α := -ε) (β := ε) (hcont := hcont_line)).1
      hconv_line
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
    exact ⟨by linarith, by linarith⟩
  have hnonneg : 0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) 0 :=
    hderiv2 0 h0
  have hline_eq :
      deriv (deriv (fun s : ℝ => f (x + s • z))) 0 =
        star z ⬝ᵥ (hessianMatrix f x *ᵥ z) := by
    simpa using
      (line_second_deriv_eq_quadratic_form (hopen := hopen) (hcont := hcont)
        (y := x) (z := z) (t := 0) (ht := by simpa using hx))
  have hquad_nonneg : 0 ≤ star z ⬝ᵥ (hessianMatrix f x *ᵥ z) := by
    simpa [hline_eq] using hnonneg
  simpa using hquad_nonneg

/-- Positive semidefinite Hessian implies convexity. -/
lemma convexOn_of_hessian_posSemidef {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC : Convex ℝ C) (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C)
    (hpos : ∀ x ∈ C, Matrix.PosSemidef (hessianMatrix f x)) :
    ConvexOn ℝ C f := by
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  set z : Fin n → ℝ := y - x
  let g : ℝ → ℝ := fun t => f (x + t • z)
  have hmem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • z ∈ C := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hmem' : (1 - t) • x + t • y ∈ C := by
      have hsum : (1 - t) + t = 1 := by linarith
      exact hC hx hy (by linarith) ht0 hsum
    have hcombo : x + t • z = (1 - t) • x + t • y := by
      ext i
      simp [z, sub_eq_add_neg]
      ring
    simpa [hcombo] using hmem'
  have hmem_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x + t • z ∈ C := by
    intro t ht
    exact hmem_Icc t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hcont_line : ContDiffOn ℝ 2 g (Set.Ioo 0 1) :=
    contDiffOn_line_restrict (hcont := hcont) (y := x) (z := z) (a := 0) (b := 1) hmem_Ioo
  have hcont_f : ContinuousOn f C := hcont.continuousOn
  have hcont_line_map : Continuous fun t : ℝ => x + t • z := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const))
  have hcont_g : ContinuousOn g (Set.Icc 0 1) := by
    have hmaps : Set.MapsTo (fun t : ℝ => x + t • z) (Set.Icc 0 1) C := by
      intro t ht
      exact hmem_Icc t ht
    simpa [g] using! hcont_f.comp hcont_line_map.continuousOn hmaps
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
    hcont_line.differentiableOn (by decide)
  have hcont_deriv : ContDiffOn ℝ 1 (deriv g) (Set.Ioo 0 1) :=
    hcont_line.deriv_of_isOpen isOpen_Ioo (by decide)
  have hdiff_deriv : DifferentiableOn ℝ (deriv g) (Set.Ioo 0 1) :=
    hcont_deriv.differentiableOn (by decide)
  have hnonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv^[2] g t := by
    intro t ht
    have htC : x + t • z ∈ C := hmem_Ioo t ht
    have hpos_t := hpos (x + t • z) htC
    have hquad_nonneg :
        0 ≤ star z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) :=
      by
        have hquad_nonneg' :
            0 ≤ z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) :=
          by simpa using (Matrix.posSemidef_iff_dotProduct_mulVec
            (M := hessianMatrix f (x + t • z))).1 hpos_t |>.2 z
        simpa using hquad_nonneg'
    have hline_eq :
        deriv (deriv (fun s : ℝ => f (x + s • z))) t =
          star z ⬝ᵥ (hessianMatrix f (x + t • z) *ᵥ z) := by
      simpa [g] using
        (line_second_deriv_eq_quadratic_form (hopen := hopen) (hcont := hcont)
          (y := x) (z := z) (t := t) htC)
    have hnonneg' : 0 ≤ deriv (deriv (fun s : ℝ => f (x + s • z))) t := by
      simpa [hline_eq] using hquad_nonneg
    simpa [g] using hnonneg'
  have hconv_line : ConvexOn ℝ (Set.Icc 0 1) g :=
    convexOn_of_deriv2_nonneg (D := Set.Icc 0 1) (hD := convex_Icc 0 1)
      (hf := hcont_g) (hf' := by simpa [interior_Icc] using hdiff_g)
      (hf'' := by simpa [interior_Icc] using hdiff_deriv)
      (hf''_nonneg := by simpa [interior_Icc] using hnonneg)
  have ha' : a = 1 - b := by linarith
  have hcombo : x + b • z = (1 - b) • x + b • y := by
    ext i
    simp [z, sub_eq_add_neg]
    ring
  have hcombo' : x + b • z = a • x + b • y := by
    simpa [ha'] using hcombo
  have hxy : x + z = y := by
    ext i
    simp [z, sub_eq_add_neg]
  have hineq := hconv_line.2 (x := 0) (y := 1) (by simp) (by simp) ha hb hab
  have hineq' : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa [g, hcombo', hxy, smul_eq_mul] using hineq
  simpa [smul_eq_mul] using hineq'

/-- Let `f` be a twice continuously differentiable real-valued function on an open
convex set `C` in `ℝ^n`. Then `f` is convex on `C` iff its Hessian matrix
`Q_x = (q_ij(x))` with `q_ij(x) = ∂^2 f / ∂ ξ_i ∂ ξ_j (x)` is positive semidefinite
for every `x ∈ C`. -/
theorem convexOn_iff_hessian_posSemidef {n : Nat} {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hC : Convex ℝ C) (hopen : IsOpen C)
    (hcont : ContDiffOn ℝ 2 f C) :
    ConvexOn ℝ C f ↔
      ∀ x ∈ C,
        Matrix.PosSemidef (fun i j : Fin n =>
          deriv (fun t : ℝ => deriv (fun s : ℝ =>
            f (x + s • (Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)) +
              t • (Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)))) 0) 0) := by
  classical
  constructor
  · intro hconv x hx
    have hpos := hessian_posSemidef_of_convexOn (hopen := hopen)
      (hcont := hcont) hconv x hx
    simpa [hessianMatrix] using! hpos
  · intro hpos
    have hconv := convexOn_of_hessian_posSemidef (hC := hC) (hopen := hopen)
      (hcont := hcont) (by simpa [hessianMatrix] using! hpos)
    simpa using hconv

end
