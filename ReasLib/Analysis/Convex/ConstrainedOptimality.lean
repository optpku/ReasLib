/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.Subdifferential.Optimality
public import ReasLib.Analysis.Convex.Distance
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.NormalCone
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
import ReasLib.Analysis.Convex.Polyhedral.MatrixPresentation
import ReasLib.Optimization.Farkas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Linarith
/-!
# Subgradients and constrained convex minimizers

Adding the extended indicator turns minimization over a convex set into
unconstrained minimization. When the relative interiors of the feasible
set and the effective domain intersect, a feasible point minimizes the
proper convex objective exactly when some subgradient has its negative
in the feasible set's normal cone. Equivalently, that subgradient is
nonnegative on all feasible displacements. In finite coordinates the
necessity also holds for a polyhedral constraint set meeting the relative
interior of the effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 27.
-/

@[expose] public section

open scoped BigOperators Pointwise

universe u

section
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- minimizing `f` on `C` is equivalent to globally minimizing
`f + δ_ C`. -/
lemma isMinOn_add_extendedIndicator_univ_iff
    {f : E → EReal} (hf : IsProperExtendedRealFunction f)
    {C : Set E} {xStar : E} (hxStar : xStar ∈ C) :
    IsMinOn f C xStar ↔ IsMinOn (f + δ_ C) Set.univ xStar := by
  -- Rewrite both minimizer statements to pointwise comparison inequalities.
  rw [isMinOn_iff, isMinOn_univ_iff]
  constructor
  · intro hmin y
    by_cases hy : y ∈ C
    · -- On feasible points, the indicator vanishes and the objectives agree.
      simpa [extendedIndicator_of_mem hxStar, extendedIndicator_of_mem hy] using hmin y hy
    · -- Outside `C`, the constrained objective is `⊤`, so the inequality is automatic.
      have hxValue : (f + δ_ C) xStar = f xStar := by
        simp [Pi.add_apply, extendedIndicator_of_mem hxStar]
      have hyValue : (f + δ_ C) y = ⊤ := by
        simp [Pi.add_apply, extendedIndicator_of_not_mem hy, EReal.add_top_of_ne_bot (hf.ne_bot y)]
      rw [hxValue, hyValue]
      exact le_top
  · intro hmin y hy
    -- Restrict the global indicator objective back to feasible comparison points.
    simpa [extendedIndicator_of_mem hxStar, extendedIndicator_of_mem hy] using hmin y

/-- the relative-interior qualification provides a finite point of
`effective_domain (f + δ_ C)`. -/
lemma effectiveDomain_add_extendedIndicator_nonempty_of_qualification
    {f : E → EReal} {C : Set E}
    (hri : (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ C).Nonempty) :
    (effective_domain (f + δ_ C)).Nonempty := by
  rcases hri with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  have hxDom : x ∈ effective_domain f :=
    intrinsicInterior_subset hx.1
  have hxC : x ∈ C :=
    intrinsicInterior_subset hx.2
  -- At a qualified feasible point the indicator is `0`, so the sum stays finite.
  simpa [effective_domain, extendedIndicator_of_mem hxC] using hxDom

/-- the qualified sum rule rewrites `∂ (f + δ_ C)(xStar)` as the sum of
the subdifferential of `f` and the normal cone to `C`. -/
lemma subdifferential_add_extendedIndicator_eq_subdifferential_add_normalCone
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f)
    {C : Set E} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ C).Nonempty)
    (xStar : E) :
    subdifferential (f + δ_ C) xStar = ∂ f(xStar) + N[C](xStar) := by
  let F : Fin 2 → E → EReal := ![f, δ_ C]
  have hneBot : ∀ i : Fin 2, ∀ y : E, F i y ≠ ⊥ := by
    intro i y
    fin_cases i
    · simpa [F] using hf.ne_bot y
    · by_cases hy : y ∈ C <;> simp [F, hy]
  have hconvF : ∀ i : Fin 2, is_convex_function (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hconv
    · simpa [F] using extendedIndicator_isConvexFunction_of_convex C hC
  have hqual : (⋂ i : Fin 2, intrinsicInterior ℝ (effective_domain (F i))).Nonempty := by
    rcases hri with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simp only [Set.mem_iInter]
    intro i
    fin_cases i
    · simpa [F] using hx.1
    · simpa [F, effective_domain_extendedIndicator] using hx.2
  -- Apply the finite-sum rule to the two-term family `f, δ_ C`.
  simpa [F, Fin.sum_univ_two, subdifferential_extended_indicator_eq_normal_cone] using!
    Subdifferential.sum_eq_of_intrinsicInterior
      F xStar hneBot hconvF hqual

/-- stationarity in `∂ f(xStar) + N[C](xStar)` is equivalent to the
existence of a subgradient whose negation lies in the normal cone. -/
lemma zero_mem_subdifferential_add_normalCone_iff
    {f : E → EReal} {C : Set E} {xStar : E} :
    (0 : Module.Dual ℝ E) ∈ ∂ f(xStar) + N[C](xStar) ↔
      ∃ g : Module.Dual ℝ E, g ∈ ∂ f(xStar) ∧ -g ∈ N[C](xStar) := by
  constructor
  · intro hzero
    rw [Set.mem_add] at hzero
    rcases hzero with ⟨g, hg, n, hn, hsum⟩
    -- Normalize the additive witness `g + n = 0` to the cone condition `n = -g`.
    refine ⟨g, hg, ?_⟩
    have hnEq : n = -g := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum)
    simpa [hnEq] using hn
  · rintro ⟨g, hg, hcone⟩
    -- Use `g` and `-g` as the canonical witnesses in the pointwise set sum.
    rw [Set.mem_add]
    refine ⟨g, hg, -g, hcone, ?_⟩
    simp

-- Proof sketch: rewrite constrained optimality on `C` as unconstrained optimality of
-- `f + δ_C`, then apply Fermat's criterion to that extended-real objective. Use the
-- relative-interior qualification to invoke the convex sum rule
-- `∂ (f + δ_C) (xStar) = ∂ f xStar + ∂ δ_C xStar`, and identify
-- `∂ δ_C xStar` with `N[C](xStar)`; finally rewrite
-- `0 ∈ ∂ f xStar + N[C](xStar)` as the existence of
-- `g ∈ ∂ f xStar` with `-g ∈ N[C](xStar)`.
/-- necessary and sufficient optimality conditions for convex constrained
optimization. If `f` is a proper convex extended-real-valued function, `C` is convex, and
`ri(dom f) ∩ ri(C) ≠ ∅`, then a feasible point `xStar ∈ C` minimizes `f` on `C` if and only if
there exists a subgradient `g ∈ ∂ f(xStar)` whose negation belongs to the normal cone
`N[C](xStar)`. -/
theorem isMinOn_iff_exists_subgradient_neg_mem_normal_cone
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f)
    {C : Set E} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ C).Nonempty)
    {xStar : E} (hxStar : xStar ∈ C) :
    IsMinOn f C xStar ↔
      ∃ g : Module.Dual ℝ E, g ∈ ∂ f(xStar) ∧ -g ∈ N[C](xStar) := by
  -- Route correction: follow the source proof through the indicator objective, then rewrite the
  -- resulting Fermat stationarity condition with the qualified sum rule and the normal-cone API.
  rw [isMinOn_add_extendedIndicator_univ_iff (f := f) hf (C := C) hxStar]
  rw [isMinOn_univ_iff_zero_mem_subdifferential
    (f := f + δ_ C)
    (effectiveDomain_add_extendedIndicator_nonempty_of_qualification (f := f) (C := C) hri)]
  rw [subdifferential_add_extendedIndicator_eq_subdifferential_add_normalCone
    (f := f) hf hconv (C := C) hC hri xStar]
  exact zero_mem_subdifferential_add_normalCone_iff (f := f) (C := C) (xStar := xStar)

-- Downstream Chapter 3 files use this properness-exported companion name for the same
-- optimality criterion.
/-- For a proper convex function `f` and a convex set `C` with
`ri(dom f) ∩ ri(C) ≠ ∅`, a feasible point `xStar ∈ C` minimizes `f` on `C` if and only if there exists a
subgradient `g ∈ ∂ f(xStar)` whose negation belongs to the normal cone `N[C](xStar)`. -/
theorem isMinOn_iff_exists_subgradient_neg_mem_normal_cone_of_proper
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f)
    {C : Set E} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ C).Nonempty)
    {xStar : E} (hxStar : xStar ∈ C) :
    IsMinOn f C xStar ↔
      ∃ g : Module.Dual ℝ E, g ∈ ∂ f(xStar) ∧ -g ∈ N[C](xStar) := by
  -- Reuse the source-facing owner theorem verbatim; this name just exports properness explicitly.
  simpa using
    isMinOn_iff_exists_subgradient_neg_mem_normal_cone
      (f := f) hf hconv (C := C) hC hri (xStar := xStar) hxStar

/-- For a proper convex function `f` and a convex set `C` with
`ri(dom f) ∩ ri(C) ≠ ∅`, a feasible point minimizes `f` on `C` exactly when some
subgradient is nonnegative on every feasible displacement. -/
theorem isMinOn_iff_exists_subgradient_nonneg_on_convex_set
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hconv : is_convex_function f)
    {C : Set E} (hC : Convex ℝ C)
    (hri : (intrinsicInterior ℝ (effective_domain f) ∩ intrinsicInterior ℝ C).Nonempty)
    {xStar : E} (hxStar : xStar ∈ C) :
    IsMinOn f C xStar ↔
      ∃ g : Module.Dual ℝ E,
        g ∈ ∂ f(xStar) ∧ ∀ x ∈ C, 0 ≤ g (x - xStar) := by
  rw [isMinOn_iff_exists_subgradient_neg_mem_normal_cone_of_proper
    (f := f) hf hconv hC hri hxStar]
  constructor
  · rintro ⟨g, hg, hgcone⟩
    refine ⟨g, hg, ?_⟩
    simpa using (mem_normal_cone C hxStar (-g)).1 hgcone
  · rintro ⟨g, hg, hgineq⟩
    refine ⟨g, hg, ?_⟩
    exact (mem_normal_cone C hxStar (-g)).2 (by simpa using hgineq)

end

/-- A point `x` is a minimizer of `h` relative to `C` when `x ∈ C` and `h x` realizes the
infimum of the restriction of `h` to `C`. -/
def IsRelativeMinimizerOn {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Prop :=
  x ∈ C ∧ h x = ⨅ y : C, h y

/-- A constraint qualification for the normal-cone characterization of constrained minimizers:
either `ri (dom h)` meets `ri C`, or `C` is polyhedral and `ri (dom h)` meets `C`. -/
def HasRelativeMinimizerSubgradientQualification {n : ℕ} (h : (Fin n → ℝ) → EReal)
    (C : Set (Fin n → ℝ)) : Prop :=
  Set.Nonempty
      (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) ∩
        euclideanRelativeInterior_fin n C) ∨
    (IsPolyhedralConvexSet n C ∧
      Set.Nonempty
        (euclideanRelativeInterior_fin n (effectiveDomain (Set.univ : Set (Fin n → ℝ)) h) ∩ C))

/-- A supporting slope of `h` at `x` whose negation lies in the normal cone to `C`
forces `x` to attain the constrained infimum. -/
lemma relativeMinimizerOn_of_subgradient_neg_mem_normalCone
    {n : ℕ} {h : (Fin n → ℝ) → EReal} {C : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    {xStar : Module.Dual ℝ (Fin n → ℝ)}
    (hxSub : xStar ∈ subgradientInequalitySet h x)
    (hxNormal : -xStar ∈ normal_cone C x) :
    IsRelativeMinimizerOn h C x := by
  rcases (mem_normal_cone_iff.1 hxNormal) with ⟨hxC, hxNormalIneq⟩
  refine ⟨hxC, le_antisymm ?_ ?_⟩
  · -- Compare `h x` with every feasible value using the subgradient and normal-cone inequalities.
    refine le_iInf ?_
    intro z
    have hzNormal : xStar (z.1 - x) ≥ 0 := by
      have hnegLe : (-xStar) (z.1 - x) ≤ 0 := hxNormalIneq z.1 z.2
      simpa using neg_nonneg.mpr hnegLe
    have hzSub : h z.1 ≥ h x + (((xStar (z.1 - x) : ℝ) : EReal)) := hxSub z.1
    have hzNormalEReal : ((0 : ℝ) : EReal) ≤ (((xStar (z.1 - x) : ℝ) : EReal)) := by
      exact_mod_cast hzNormal
    have hzStep : h x + (0 : EReal) ≤ h x + (((xStar (z.1 - x) : ℝ) : EReal)) := by
      calc
        h x + (0 : EReal) = (0 : EReal) + h x := by simp
        _ ≤ (((xStar (z.1 - x) : ℝ) : EReal)) + h x := by
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_right hzNormalEReal (h x)
        _ = h x + (((xStar (z.1 - x) : ℝ) : EReal)) := by simp [add_comm]
    calc
      h x = h x + (0 : EReal) := by simp
      _ ≤ h x + (((xStar (z.1 - x) : ℝ) : EReal)) := hzStep
      _ ≤ h z.1 := hzSub
  · -- The restricted infimum is always bounded above by the value at the feasible point `x`.
    exact iInf_le (fun z : C => h z) ⟨x, hxC⟩

open scoped Matrix

private lemma intrinsicInterior_inter_affineSpan
    {n : ℕ} {D C : Set (Fin n → ℝ)} (hC : Convex ℝ C)
    (h : (intrinsicInterior ℝ D ∩ C).Nonempty) :
    (intrinsicInterior ℝ D ∩
      intrinsicInterior ℝ (C ∩ (affineSpan ℝ D : Set (Fin n → ℝ)))).Nonempty := by
  obtain ⟨z, hzD, hzC⟩ := h
  obtain ⟨hzM, r, hr, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.mp hzD
  let M := affineSpan ℝ D
  have hCM : Convex ℝ (C ∩ (M : Set (Fin n → ℝ))) := hC.inter M.convex
  have hz : z ∈ closure (intrinsicInterior ℝ (C ∩ (M : Set (Fin n → ℝ)))) := by
    rw [hCM.closure_intrinsicInterior]
    exact subset_closure ⟨hzC, hzM⟩
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hz r hr
  have hyM : y ∈ M := (intrinsicInterior_subset hy).2
  refine ⟨y, ?_, hy⟩
  apply mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.mpr
  refine ⟨hyM, r - dist z y, sub_pos.mpr hdist, ?_⟩
  intro w hw
  apply hball
  refine ⟨?_, hw.2⟩
  have hwy := Metric.mem_closedBall.mp hw.1
  apply Metric.mem_closedBall.mpr
  calc
    dist w z ≤ dist w y + dist y z := dist_triangle _ _ _
    _ ≤ r := by rw [dist_comm y z]; linarith

private lemma exists_normalCone_agree_on_direction
    {n : ℕ} {C : Set (Fin n → ℝ)} {M : AffineSubspace ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} (hC : IsPolyhedralConvexSet n C)
    {g : Module.Dual ℝ (Fin n → ℝ)}
    (hg : g ∈ N[C ∩ (M : Set (Fin n → ℝ))](x)) :
    ∃ q ∈ N[C](x), ∀ d ∈ M.direction, g d = q d := by
  classical
  obtain ⟨hx, hg⟩ := mem_normal_cone_iff.mp hg
  obtain ⟨m, A, b, hA⟩ := (isPolyhedralConvexSet_iff_is_polyhedron C).mp hC
  have hCmem (y : Fin n → ℝ) : y ∈ C ↔ A *ᵥ y ≤ b := by
    rw [hA, mem_primal_feasible_region_iff]
  -- A basis of the annihilator gives equations for the affine space through `x`.
  let W := M.direction.dualAnnihilator
  letI : Module.Free ℝ ↥W := Module.Free.of_divisionRing ℝ ↥W
  let I := Fin (Module.finrank ℝ W)
  let basis : Module.Basis I ℝ W := Module.finBasis ℝ W
  let L : Matrix I (Fin n) ℝ := fun i => (dotProductEquiv ℝ (Fin n)).symm (basis i).val
  have hL (i : I) (y : Fin n → ℝ) : L i ⬝ᵥ y = (basis i).val y := by
    have h := dotProductEquiv_apply_apply ℝ (Fin n) (L i) y
    simpa [L] using h.symm
  have hLzero (d : Fin n → ℝ) (hd : d ∈ M.direction) : L *ᵥ d = 0 := by
    funext i
    change L i ⬝ᵥ d = 0
    rw [hL]
    exact (Submodule.mem_dualAnnihilator (W := M.direction) (basis i).val).mp
      (basis i).property d hd
  have hMmem (y : Fin n → ℝ) : y ∈ M ↔ L *ᵥ y = L *ᵥ x := by
    have hdir : y - x ∈ M.direction ↔ y ∈ M :=
      AffineSubspace.vsub_right_mem_direction_iff_mem hx.2 y
    rw [← hdir, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    constructor
    · intro hy
      funext i
      have hi := hy (basis i).val (basis i).property
      change L i ⬝ᵥ y = L i ⬝ᵥ x
      rw [map_sub] at hi
      rw [hL, hL]
      exact sub_eq_zero.mp hi
    · intro hy
      let eval : W →ₗ[ℝ] ℝ := (Module.Dual.eval ℝ (Fin n → ℝ) (y - x)).comp W.subtype
      have heval : eval = 0 := by
        apply basis.ext
        intro i
        have hi := congrFun hy i
        change L i ⬝ᵥ y = L i ⬝ᵥ x at hi
        rw [hL, hL] at hi
        change (basis i).val (y - x) = 0
        rw [map_sub, hi, sub_self]
      intro φ hφ
      exact LinearMap.congr_fun heval ⟨φ, hφ⟩
  -- Append both signs of the equations to the rows for `C`.
  let B : Matrix (Fin m ⊕ (I ⊕ I)) (Fin n) ℝ := Sum.elim A (Sum.elim L (-L))
  let rhs : Fin m ⊕ (I ⊕ I) → ℝ := Sum.elim b (Sum.elim (L *ᵥ x) (-(L *ᵥ x)))
  have hB (y : Fin n → ℝ) :
      B *ᵥ y = Sum.elim (A *ᵥ y) (Sum.elim (L *ᵥ y) (-(L *ᵥ y))) := by
    funext i
    rcases i with i | (i | i)
    · rfl
    · rfl
    · change (-L i) ⬝ᵥ y = -(L i ⬝ᵥ y)
      exact neg_dotProduct (L i) y
  have hsys (y : Fin n → ℝ) : B *ᵥ y ≤ rhs ↔ y ∈ C ∧ y ∈ M := by
    rw [hB, hCmem, hMmem]
    constructor
    · intro hy
      exact ⟨fun i => hy (Sum.inl i), le_antisymm
        (fun i => hy (Sum.inr (Sum.inl i)))
        (fun i => neg_le_neg_iff.mp (hy (Sum.inr (Sum.inr i))))⟩
    · rintro ⟨hy, heq⟩ (i | (i | i))
      · exact hy i
      · exact le_of_eq (congrFun heq i)
      · exact le_of_eq (congrArg Neg.neg (congrFun heq i))
  let c := (dotProductEquiv ℝ (Fin n)).symm g
  have hc (y : Fin n → ℝ) : c ⬝ᵥ y = g y := by
    have h := dotProductEquiv_apply_apply ℝ (Fin n) c y
    simpa [c] using h.symm
  have hvalid : ∀ ⦃y⦄, y ∈ {y | B *ᵥ y ≤ rhs} → c ⬝ᵥ y ≤ c ⬝ᵥ x := by
    intro y hy
    rw [hc, hc]
    have hi := hg y ((hsys y).mp hy)
    rwa [map_sub, sub_nonpos] at hi
  obtain ⟨u, hu, huc, hub⟩ :=
    (valid_iff_exists_nonneg_row_multiplier B rhs c (c ⬝ᵥ x)
      ⟨x, (hsys x).mpr hx⟩).mp hvalid
  let uC := u ∘ Sum.inl
  let uM := u ∘ Sum.inr
  have huSplit : u = Sum.elim uC uM := by
    funext i
    cases i <;> rfl
  let q := dotProductEquiv ℝ (Fin n) (uC ᵥ* A)
  have hq (y : Fin n → ℝ) : q y = uC ⬝ᵥ A *ᵥ y := by
    rw [Matrix.dotProduct_mulVec]
    exact dotProductEquiv_apply_apply ℝ (Fin n) (uC ᵥ* A) y
  have hsplit (y : Fin n → ℝ) :
      g y = q y + uM ⬝ᵥ Sum.elim (L *ᵥ y) (-(L *ᵥ y)) := by
    rw [← hc, ← huc, ← Matrix.dotProduct_mulVec, hq, hB, huSplit,
      sumElim_dotProduct_sumElim]
  have hactive : u ⬝ᵥ rhs = c ⬝ᵥ x := by
    refine le_antisymm hub ?_
    rw [← huc, ← Matrix.dotProduct_mulVec]
    exact dotProduct_le_dotProduct_of_nonneg_left ((hsys x).mpr hx) hu
  -- Tightness at `x` makes the contribution from the original rows a normal to `C`.
  have hqactive : uC ⬝ᵥ b = q x := by
    rw [hc x, hsplit x, huSplit, show rhs = Sum.elim b
      (Sum.elim (L *ᵥ x) (-(L *ᵥ x))) from rfl, sumElim_dotProduct_sumElim] at hactive
    exact add_right_cancel hactive
  refine ⟨q, mem_normal_cone_iff.mpr ⟨hx.1, ?_⟩, ?_⟩
  · intro y hy
    rw [map_sub, sub_nonpos, hq y, ← hqactive]
    exact dotProduct_le_dotProduct_of_nonneg_left ((hCmem y).mp hy) (fun i => hu (Sum.inl i))
  · intro d hd
    have hz : Sum.elim (L *ᵥ d) (-(L *ᵥ d)) = (0 : I ⊕ I → ℝ) := by
      rw [hLzero d hd, neg_zero]
      funext i
      cases i <;> rfl
    rw [hsplit d, hz, dotProduct_zero, add_zero]

/-- For a proper convex function `h` and a nonempty convex set `C`, a subgradient
whose negation belongs to the normal cone guarantees that `x` attains the infimum on `C`.
The condition is also necessary when the relative interiors of the effective domain and `C`
meet, or when `C` is polyhedral and meets the relative interior of the effective domain. -/
theorem relativeMinimizerOn_subgradient_normalCone
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ)) (x : Fin n → ℝ)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCconvex : Convex ℝ C) :
    ((∃ xStar ∈ subgradientInequalitySet h x, -xStar ∈ N[C](x)) →
      IsRelativeMinimizerOn h C x) ∧
      (HasRelativeMinimizerSubgradientQualification h C →
        (IsRelativeMinimizerOn h C x ↔
          ∃ xStar ∈ subgradientInequalitySet h x, -xStar ∈ N[C](x))) := by
  have hsuff : (∃ g ∈ subgradientInequalitySet h x, -g ∈ N[C](x)) →
      IsRelativeMinimizerOn h C x := by
    rintro ⟨g, hg, hn⟩
    exact relativeMinimizerOn_of_subgradient_neg_mem_normalCone hg hn
  refine ⟨hsuff, fun hqual => ⟨?_, hsuff⟩⟩
  intro hmin
  have hminOn : IsMinOn h C x := isMinOn_iff.mpr fun y hy => by
    rw [hmin.2]
    exact iInf_le (fun z : C => h z) ⟨y, hy⟩
  have hf : IsProperExtendedRealFunction h := ⟨fun y => hproper.2.2 y (by simp), by
    rw [← effectiveDomain_univ_eq_effective_domain]
    exact properConvexFunctionOn_effectiveDomain_nonempty hproper⟩
  have hconv := (convexFunctionOn_univ_iff_is_convex_function h).mp hproper.1
  have hsub := subgradientInequalitySet_eq_subdifferential_of_nonempty_domain
    hf.effective_domain_nonempty x
  rw [hsub]
  rcases hqual with hri | ⟨hpoly, hri⟩
  · simp only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] at hri
    exact (isMinOn_iff_exists_subgradient_neg_mem_normal_cone hf hconv hCconvex hri hmin.1).mp
      hminOn
  · simp only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] at hri
    let M := affineSpan ℝ (effective_domain h)
    have hxD : x ∈ effective_domain h := by
      obtain ⟨z, hzD, hzC⟩ := hri
      exact mem_effective_domain.mpr
        ((isMinOn_iff.mp hminOn z hzC).trans_lt
          (mem_effective_domain.mp (intrinsicInterior_subset hzD)))
    have hxM : x ∈ M := subset_affineSpan ℝ _ hxD
    have hminM : IsMinOn h (C ∩ (M : Set (Fin n → ℝ))) x := by
      exact isMinOn_iff.mpr fun z hz => isMinOn_iff.mp hminOn z hz.1
    obtain ⟨g, hg, hn⟩ :=
      (isMinOn_iff_exists_subgradient_neg_mem_normal_cone hf hconv
        (hCconvex.inter M.convex) (intrinsicInterior_inter_affineSpan hCconvex hri)
        ⟨hmin.1, hxM⟩).mp hminM
    obtain ⟨q, hq, hagree⟩ := exists_normalCone_agree_on_direction hpoly hn
    -- The replacement slope agrees with `g` on every effective-domain displacement.
    refine ⟨-q, mem_subdifferential_iff_mem_inequalitySet.mpr ⟨hxD, ?_⟩, by simpa using hq⟩
    change SatisfiesSubgradientInequality h x (-q)
    intro y
    by_cases hy : y ∈ effective_domain h
    · have hd : y - x ∈ M.direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) hxM
      have heq : (-q) (y - x) = g (y - x) := by
        simpa using (congrArg Neg.neg (hagree (y - x) hd)).symm
      rw [heq]
      exact (mem_subdifferential_iff_mem_inequalitySet.mp hg).2 y
    · have hyTop : h y = ⊤ := by
        by_contra hne
        exact hy (mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hne))
      rw [hyTop]
      exact le_top
