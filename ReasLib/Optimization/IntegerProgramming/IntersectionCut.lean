/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.Optimization.Constraints.ValidInequality
public import ReasLib.Optimization.IntegerProgramming.CornerPolyhedron
public import ReasLib.Optimization.MixedInteger
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import ReasLib.Data.Real.Supremum

/-!
# Intersection cuts for corner polyhedra

A corner point is obtained by adding a nonnegative combination of rays to an apex.
For a closed convex set containing the apex in its interior, each intersection-cut
coefficient is the reciprocal of the exit parameter on its ray, or zero for a ray
that stays in the set. The coefficients can also be expressed as values of the gauge
of the set translated to the origin.

If the interior avoids the relevant mixed-integer lattice, lattice points of the
corner satisfy the cut inequality with right-hand side one. The module also proves
monotonicity under inclusion of the convex set and describes the equality line in
a two-ray corner.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.
-/

open scoped BigOperators Matrix

public section

noncomputable section

open ReasLib.Optimization.IntegerProgramming.CornerPolyhedron (mixedIntegerPrefixLattice)

namespace IntersectionCut

variable {n p k : ℕ}

/-- The point in `ℝ^n` obtained from the apex `xbar` by moving along the corner rays with
coefficients `λ`. -/
@[expose] def corner_point
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) : Fin n → ℝ :=
  xbar + ∑ j : Fin k, coeffs j • rays j

/-- `corner_point xbar rays λ` is the apex plus the ray combination with coefficients `λ`. -/
theorem corner_point_def
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    corner_point xbar rays coeffs = xbar + ∑ j : Fin k, coeffs j • rays j := rfl

/-- Moving along one coefficient axis realizes the corresponding ambient ray. -/
lemma cornerPoint_smul_single
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k)
    (t : ℝ) :
    corner_point xbar rays (t • Pi.single j (1 : ℝ)) = xbar + t • rays j := by
  classical
  -- Collapse the finite ray sum to its chosen coordinate.
  rw [corner_point_def]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _hi hij
    simp [hij]
  · simp

/-- The corner-point map preserves affine combinations of coefficient vectors with two
weights summing to one. -/
lemma cornerPoint_convexCombo {k n : ℕ}
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (s q : Fin k → ℝ)
    (c d : ℝ)
    (hcd : c + d = 1) :
    corner_point xbar rays (c • s + d • q) =
      c • corner_point xbar rays s + d • corner_point xbar rays q := by
  -- Expand the affine ray map; `c + d = 1` supplies the apex coefficient.
  ext i
  simp only [corner_point_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    add_mul, Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hxbar : xbar i = c * xbar i + d * xbar i := by
    calc
      xbar i = (c + d) * xbar i := by rw [hcd]; simp
      _ = c * xbar i + d * xbar i := by ring
  nth_rewrite 1 [hxbar]
  ring

/-- The affine corner-point map is continuous in its coefficient vector. -/
lemma continuous_cornerPoint {k n : ℕ}
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    Continuous (corner_point xbar rays) := by
  -- Express the ray combination as a finite sum of continuous scalar multiples.
  unfold corner_point
  apply continuous_const.add
  refine continuous_finsetSum Finset.univ ?_
  intro j hj
  exact (continuous_apply j).smul continuous_const

/-- The corner polyhedron determined by apex `xbar` and rays `rays`, encoded in the
nonnegative ray-coordinate space. -/
@[expose] def corner_polyhedron
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    Set (Fin k → ℝ) :=
  {coeffs |
    (∀ j : Fin k, 0 ≤ coeffs j) ∧
      corner_point xbar rays coeffs ∈ mixedIntegerPrefixLattice hpn}

/-- Membership in `corner_polyhedron hpn xbar rays` means nonnegative ray coefficients whose
associated point lies in `ℤ^p × ℝ^(n - p)`. -/
theorem mem_corner_polyhedron_iff
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ) :
    coeffs ∈ corner_polyhedron hpn xbar rays ↔
      (∀ j : Fin k, 0 ≤ coeffs j) ∧
        corner_point xbar rays coeffs ∈ mixedIntegerPrefixLattice hpn := Iff.rfl

/-- The ambient realization of the corner polyhedron, obtained by mapping feasible
ray coefficients to their corresponding points in `ℝ^n`. -/
@[expose] def ambient_corner_polyhedron
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  corner_point xbar rays '' corner_polyhedron hpn xbar rays

/-- Membership in the ambient corner polyhedron means that the point is represented by a
feasible coefficient vector for the given apex and rays. -/
theorem mem_ambient_corner_polyhedron_iff
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (x : Fin n → ℝ) :
    x ∈ ambient_corner_polyhedron hpn xbar rays ↔
      ∃ coeffs : Fin k → ℝ,
        coeffs ∈ corner_polyhedron hpn xbar rays ∧
          corner_point xbar rays coeffs = x := Iff.rfl

/-- The admissible nonnegative real parameters `t` for which the point `xbar + t • rays j`
remains in `C`. -/
@[expose] def ray_admissible_parameters
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) : Set ℝ :=
  {t | 0 ≤ t ∧ xbar + t • rays j ∈ C}

/-- Membership in `ray_admissible_parameters C xbar rays j` is exactly the conjunction
`0 ≤ t` and `xbar + t • rays j ∈ C`. -/
theorem mem_ray_admissible_parameters_iff
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k)
    (t : ℝ) :
    t ∈ ray_admissible_parameters C xbar rays j ↔
      0 ≤ t ∧ xbar + t • rays j ∈ C := Iff.rfl

/-- The ray-intersection parameter `αⱼ` of `C` along the `j`th ray from `xbar`, allowing the
value `∞` exactly when the admissible real ray lengths are unbounded above. -/
@[expose] def ray_intersection_parameter
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) : ENNReal :=
  sSup (ENNReal.ofReal '' ray_admissible_parameters C xbar rays j)

/-- `ray_intersection_parameter C xbar rays j` is the supremum of the admissible nonnegative
real ray lengths along `rays j`, viewed in `ℝ≥0∞`. -/
theorem ray_intersection_parameter_def
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) :
    ray_intersection_parameter C xbar rays j =
      sSup (ENNReal.ofReal '' ray_admissible_parameters C xbar rays j) :=
  rfl

/-- The coefficient of the intersection cut attached to `C`, namely `1 / αⱼ` with the convention
that the coefficient is `0` when `αⱼ = ∞`. -/
@[expose] def intersection_cut_coeff
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) : ℝ :=
  ((ray_intersection_parameter C xbar rays j).toReal)⁻¹

/-- The intersection-cut coefficient is the reciprocal of the corresponding ray-intersection
parameter after converting from `ℝ≥0∞` to `ℝ`. -/
theorem intersection_cut_coeff_eq_inv_ray_intersection_parameter
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) :
    intersection_cut_coeff C xbar rays j =
      ((ray_intersection_parameter C xbar rays j).toReal)⁻¹ := rfl

/-- An inequality `γ ⬝ᵥ x ≥ δ` in corner ray coordinates is an intersection cut when `δ > 0`
and its coefficients after normalization to right-hand side `1` are the intersection-cut
coefficients of a closed convex `ℤ^p × ℝ^(n - p)`-free set containing the apex in its interior. -/
@[expose] def IsIntersectionCutInequality
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (γ : Fin k → ℝ)
    (δ : ℝ) : Prop :=
  0 < δ ∧
    ∃ C : Set (Fin n → ℝ),
      IsClosed C ∧
        Convex ℝ C ∧
          xbar ∈ interior C ∧
            Disjoint (interior C) (mixedIntegerPrefixLattice hpn) ∧
              γ = δ • intersection_cut_coeff C xbar rays

/-- `IsIntersectionCutInequality hpn xbar rays γ δ` unfolds to a positive right-hand side and a
closed convex lattice-free set whose intersection-cut coefficients, scaled by `δ`, give `γ`. -/
theorem isIntersectionCutInequality_iff
    (hpn : p ≤ n)
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (γ : Fin k → ℝ)
    (δ : ℝ) :
    IsIntersectionCutInequality hpn xbar rays γ δ ↔
      0 < δ ∧
        ∃ C : Set (Fin n → ℝ),
          IsClosed C ∧
            Convex ℝ C ∧
              xbar ∈ interior C ∧
                Disjoint (interior C) (mixedIntegerPrefixLattice hpn) ∧
                  γ = δ • intersection_cut_coeff C xbar rays :=
  Iff.rfl

namespace IsIntersectionCutInequality

/-- An intersection cut has positive right-hand side. -/
theorem rhs_pos
    {hpn : p ≤ n}
    {xbar : Fin n → ℝ}
    {rays : Fin k → Fin n → ℝ}
    {γ : Fin k → ℝ}
    {δ : ℝ}
    (h : IsIntersectionCutInequality hpn xbar rays γ δ) :
    0 < δ :=
  h.1

/-- An intersection cut comes from a closed convex `ℤ^p × ℝ^(n - p)`-free set containing the apex
in its interior. Scaling its intersection-cut coefficients by `δ` recovers `γ`. -/
theorem exists_closed_convexSet
    {hpn : p ≤ n}
    {xbar : Fin n → ℝ}
    {rays : Fin k → Fin n → ℝ}
    {γ : Fin k → ℝ}
    {δ : ℝ}
    (h : IsIntersectionCutInequality hpn xbar rays γ δ) :
    ∃ C : Set (Fin n → ℝ),
      IsClosed C ∧
        Convex ℝ C ∧
          xbar ∈ interior C ∧
            Disjoint (interior C) (mixedIntegerPrefixLattice hpn) ∧
              γ = δ • intersection_cut_coeff C xbar rays :=
  h.2

end IsIntersectionCutInequality

/-- The real supremum of the nonnegative admissible parameters along `rays j` from
`xbar` in `C` equals the supremum of the strictly positive admissible parameters. -/
theorem sSup_nonnegative_ray_parameters_eq_sSup_positive_ray_parameters
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) :
    sSup {t : ℝ | 0 ≤ t ∧ xbar + t • rays j ∈ C} =
      sSup {t : ℝ | 0 < t ∧ xbar + t • rays j ∈ C} := by
  set A : Set ℝ := {t : ℝ | 0 ≤ t ∧ xbar + t • rays j ∈ C}
  set B : Set ℝ := {t : ℝ | 0 < t ∧ xbar + t • rays j ∈ C}
  by_cases hBbdd : BddAbove B
  · by_cases hBnonempty : B.Nonempty
    · have hAnonempty : A.Nonempty := by
        rcases hBnonempty with ⟨t, ht⟩
        exact ⟨t, ⟨ht.1.le, ht.2⟩⟩
      have hAbdd : BddAbove A := by
        rcases hBbdd with ⟨b, hb⟩
        refine ⟨max 0 b, ?_⟩
        intro t htA
        rcases lt_or_eq_of_le htA.1 with ht_pos | rfl
        · exact (hb ⟨ht_pos, htA.2⟩).trans (le_max_right _ _)
        · exact le_max_left _ _
      apply le_antisymm
      · -- A nonnegative admissible parameter is either positive or equal to `0`.
        refine csSup_le hAnonempty ?_
        intro t htA
        rcases lt_or_eq_of_le htA.1 with ht_pos | rfl
        · exact le_csSup hBbdd ⟨ht_pos, htA.2⟩
        · rcases hBnonempty with ⟨u, hu⟩
          exact le_trans hu.1.le (le_csSup hBbdd hu)
      · -- The positive admissible parameters form a subset of the nonnegative ones.
        refine csSup_le hBnonempty ?_
        intro t ht
        exact le_csSup hAbdd ⟨ht.1.le, ht.2⟩
    · have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBnonempty
      by_cases hxbar : xbar ∈ C
      · have hAeq : A = ({0} : Set ℝ) := by
          ext t
          constructor
          · intro htA
            have hnot_pos : ¬ 0 < t := by
              intro ht_pos
              exact hBnonempty ⟨t, ⟨ht_pos, htA.2⟩⟩
            have ht_zero : t = 0 := le_antisymm (le_of_not_gt hnot_pos) htA.1
            simp [ht_zero]
          · intro ht
            simp only [Set.mem_singleton_iff] at ht
            subst ht
            simpa [A] using hxbar
        rw [hAeq, hBempty, csSup_singleton, Real.sSup_empty]
      · have hAeq : A = ∅ := by
          ext t
          constructor
          · intro htA
            have hnot_pos : ¬ 0 < t := by
              intro ht_pos
              exact hBnonempty ⟨t, ⟨ht_pos, htA.2⟩⟩
            have ht_zero : t = 0 := le_antisymm (le_of_not_gt hnot_pos) htA.1
            subst ht_zero
            exact (hxbar (by simpa using htA.2)).elim
          · intro ht
            simp at ht
        simp [hAeq, hBempty, Real.sSup_empty]
  · have hAbdd : ¬ BddAbove A := by
      intro hA
      rcases hA with ⟨a, ha⟩
      exact hBbdd ⟨a, fun t ht ↦ ha ⟨ht.1.le, ht.2⟩⟩
    -- If the positive set is unbounded above, adjoining `0` keeps the set unbounded.
    rw [Real.sSup_of_not_bddAbove hAbdd, Real.sSup_of_not_bddAbove hBbdd]

/-- The intersection-cut coefficient along `rays j` from `xbar` is the reciprocal of the
real supremum of the positive ray parameters whose points lie in `C`. -/
theorem intersection_cut_coeff_eq_inv_sSup_positive_ray_parameters
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) :
    intersection_cut_coeff C xbar rays j =
      (sSup {t : ℝ | 0 < t ∧ xbar + t • rays j ∈ C})⁻¹ := by
  -- First convert the ENNReal supremum defining the coefficient back to a real supremum.
  have hfinite :
      ∀ r ∈ ENNReal.ofReal '' ray_admissible_parameters C xbar rays j, r ≠ ⊤ := by
    intro r hr
    rcases hr with ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_ne_top
  rw [intersection_cut_coeff_eq_inv_ray_intersection_parameter,
    ray_intersection_parameter_def, ENNReal.toReal_sSup _ hfinite]
  have himage :
      ENNReal.toReal ''
          (ENNReal.ofReal '' ray_admissible_parameters C xbar rays j) =
        ray_admissible_parameters C xbar rays j := by
    -- The admissible parameters are already nonnegative, so `toReal ∘ ofReal` is identity.
    ext t
    constructor
    · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
      rw [ENNReal.toReal_ofReal hs.1]
      exact hs
    · intro ht
      exact ⟨ENNReal.ofReal t, ⟨t, ht, rfl⟩, ENNReal.toReal_ofReal ht.1⟩
  rw [himage]
  exact congrArg (fun t : ℝ ↦ t⁻¹)
    (sSup_nonnegative_ray_parameters_eq_sSup_positive_ray_parameters C xbar rays j)

/-- The intersection-cut coefficient along `rays j` is the gauge of the translated set
`{r | xbar + r ∈ C}` evaluated at `rays j`. -/
theorem intersection_cut_coeff_eq_gauge_translated_set
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k) :
    intersection_cut_coeff C xbar rays j =
      gauge {r : Fin n → ℝ | xbar + r ∈ C} (rays j) := by
  have hImage :
      {u : ℝ | 0 < u ∧ xbar + u⁻¹ • rays j ∈ C} =
        Inv.inv '' {t : ℝ | 0 < t ∧ xbar + t • rays j ∈ C} := by
    rw [(inv_involutive : Function.Involutive (Inv.inv : ℝ → ℝ)).image_eq_preimage_symm]
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, inv_pos]
  have hPos : ∀ ⦃t : ℝ⦄, t ∈ {t : ℝ | 0 < t ∧ xbar + t • rays j ∈ C} → 0 < t := by
    intro t ht
    exact ht.1
  -- Both descriptions of the coefficient give the reciprocal of the same real supremum.
  simp only [gauge_def', Set.mem_Ioi, Set.mem_ofPred_eq]
  rw [hImage, Real.sInf_inv_image_eq_inv_sSup_of_pos hPos]
  exact intersection_cut_coeff_eq_inv_sSup_positive_ray_parameters C xbar rays j

/-- If `C₁ ⊆ C₂`, then the ray-intersection parameters are monotone along every chosen ray. -/
theorem ray_intersection_parameter_mono_of_subset
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    {C1 C2 : Set (Fin n → ℝ)}
    (hsubset : C1 ⊆ C2)
    (j : Fin k) :
    ray_intersection_parameter C1 xbar rays j ≤
      ray_intersection_parameter C2 xbar rays j := by
  -- The admissible-parameter set only grows under set inclusion, so its supremum grows as well.
  rw [ray_intersection_parameter_def, ray_intersection_parameter_def]
  refine sSup_le ?_
  rintro _ ⟨t, ht, rfl⟩
  exact le_sSup ⟨t, ⟨ht.1, hsubset ht.2⟩, rfl⟩

/-- If `xbar ∈ interior C`, then each ray-intersection parameter is positive (possibly `∞`) along
the chosen ray family. -/
theorem ray_intersection_parameter_pos_of_mem_interior
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    {C : Set (Fin n → ℝ)}
    (hxbar : xbar ∈ interior C)
    (j : Fin k) :
    0 < ray_intersection_parameter C xbar rays j := by
  -- Openness of `interior C` gives a small positive ray segment that stays in `C`.
  rw [ray_intersection_parameter_def]
  have hpreimage :
      (fun t : ℝ ↦ xbar + t • rays j) ⁻¹' interior C ∈ nhds (0 : ℝ) := by
    have hcont : Continuous fun t : ℝ ↦ xbar + t • rays j := by
      continuity
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hxbar)
  rcases Metric.mem_nhds_iff.mp hpreimage with ⟨ε, hεpos, hball⟩
  have hεmem : xbar + (ε / 2) • rays j ∈ interior C := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]
    linarith
  have hhalf_mem : ε / 2 ∈ ray_admissible_parameters C xbar rays j := by
    exact ⟨(half_pos hεpos).le, interior_subset hεmem⟩
  have hhalf_pos : (0 : ENNReal) < ENNReal.ofReal (ε / 2) := by
    exact ENNReal.ofReal_pos.mpr (half_pos hεpos)
  exact lt_of_lt_of_le hhalf_pos (le_sSup ⟨ε / 2, hhalf_mem, rfl⟩)

/-- A nonnegative real strict lower bound below
`ray_intersection_parameter C xbar rays j` can be realized by an admissible real ray parameter
strictly above that bound. -/
lemma existsAdmissibleRayParameterAbove
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (j : Fin k)
    {s : ℝ}
    (hs_nonneg : 0 ≤ s)
    (hs :
      ENNReal.ofReal s < ray_intersection_parameter C xbar rays j) :
    ∃ t : ℝ, s < t ∧ 0 ≤ t ∧ xbar + t • rays j ∈ C := by
  -- Unpack the supremum definition to get an admissible parameter whose ENNReal image is above
  -- `s`, then convert that strict ENNReal inequality back to a real inequality.
  rw [ray_intersection_parameter_def] at hs
  rcases lt_sSup_iff.mp hs with ⟨u, ⟨t, ht, rfl⟩, hu⟩
  refine ⟨t, ?_, ht.1, ht.2⟩
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_nonneg).mp hu

/-- If `C₁ ⊆ C₂` and `xbar ∈ interior C₁`, then the intersection-cut coefficients decrease from
`C₁` to `C₂` along every chosen ray. -/
theorem intersection_cut_coeff_antitone_of_subset
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    {C1 C2 : Set (Fin n → ℝ)}
    (hx1 : xbar ∈ interior C1)
    (hsubset : C1 ⊆ C2)
    (j : Fin k) :
    intersection_cut_coeff C2 xbar rays j ≤
      intersection_cut_coeff C1 xbar rays j := by
  -- The larger set has a larger ray parameter, and reciprocals reverse that order.
  let α1 := ray_intersection_parameter C1 xbar rays j
  let α2 := ray_intersection_parameter C2 xbar rays j
  have hαmono : α1 ≤ α2 := ray_intersection_parameter_mono_of_subset xbar rays hsubset j
  have hα1pos : 0 < α1 := by
    simpa [α1] using ray_intersection_parameter_pos_of_mem_interior xbar rays hx1 j
  rw [intersection_cut_coeff_eq_inv_ray_intersection_parameter,
    intersection_cut_coeff_eq_inv_ray_intersection_parameter]
  by_cases hα2top : α2 = ⊤
  · -- When the larger-set parameter is infinite, its reciprocal coefficient is `0`.
    simp [α2, hα2top, inv_nonneg, ENNReal.toReal_nonneg]
  · have hα1top : α1 ≠ ⊤ := by
      exact ne_of_lt (lt_of_le_of_lt hαmono (lt_top_iff_ne_top.mpr hα2top))
    have hα1toReal_pos : 0 < α1.toReal := by
      exact ENNReal.toReal_pos_iff.mpr ⟨hα1pos, lt_top_iff_ne_top.mpr hα1top⟩
    have hα2pos : 0 < α2 := lt_of_lt_of_le hα1pos hαmono
    have hα2toReal_pos : 0 < α2.toReal := by
      exact ENNReal.toReal_pos_iff.mpr ⟨hα2pos, lt_top_iff_ne_top.mpr hα2top⟩
    rw [inv_le_inv₀ hα2toReal_pos hα1toReal_pos]
    exact ENNReal.toReal_mono hα2top hαmono

/-- The normalized intersection-cut region for `C` at apex `xbar` consists of nonnegative
ray-coordinate vectors with intersection-cut value at least one. -/
@[expose] def cutRegion
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ) : Set (Fin k → ℝ) :=
  {s | (∀ j : Fin k, 0 ≤ s j) ∧ 1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ s}

/-- A ray-coordinate vector belongs to the cut region exactly when its coordinates are
nonnegative and its dot product with the intersection-cut coefficients is at least one. -/
theorem mem_cutRegion_iff
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (s : Fin k → ℝ) :
    s ∈ cutRegion C xbar rays ↔
      (∀ j : Fin k, 0 ≤ s j) ∧ 1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ s :=
  Iff.rfl

/-- If the apex lies in the interior of the smaller generating set, enlarging that set
decreases the intersection-cut region in ray coordinates. -/
theorem cutRegion_antitone_of_subset
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    {C1 C2 : Set (Fin n → ℝ)}
    (hx1 : xbar ∈ interior C1)
    (hsubset : C1 ⊆ C2) :
    cutRegion C2 xbar rays ⊆ cutRegion C1 xbar rays := by
  intro s hs
  rw [mem_cutRegion_iff] at hs ⊢
  rcases hs with ⟨hs_nonneg, hs_cut⟩
  have hcoeff : intersection_cut_coeff C2 xbar rays ≤ intersection_cut_coeff C1 xbar rays :=
    intersection_cut_coeff_antitone_of_subset xbar rays hx1 hsubset
  -- Nonnegative ray weights preserve the comparison of the two cut values.
  exact ⟨hs_nonneg, hs_cut.trans (dotProduct_le_dotProduct_of_nonneg_right hcoeff hs_nonneg)⟩

/-- The mixed-space intersection-cut region in nonnegative ray coordinates is computed
by concatenating the coordinate blocks of the generating set, apex, and rays. -/
@[expose] def mixedCutRegion {p q : ℕ}
    (C : Set (MixedRealPoint p q))
    (xbar : MixedRealPoint p q)
    (rays : Fin k → MixedRealPoint p q) : Set (Fin k → ℝ) :=
  cutRegion (Fin.appendEquiv p q '' C) (Fin.appendEquiv p q xbar)
    (fun j ↦ Fin.appendEquiv p q (rays j))

/-- A vector belongs to the mixed-space intersection-cut region exactly when its ray
coordinates are nonnegative and satisfy the normalized cut inequality computed in the
concatenated coordinates. -/
theorem mem_mixedCutRegion_iff {p q : ℕ}
    (C : Set (MixedRealPoint p q))
    (xbar : MixedRealPoint p q)
    (rays : Fin k → MixedRealPoint p q)
    (s : Fin k → ℝ) :
    s ∈ mixedCutRegion C xbar rays ↔
      (∀ j : Fin k, 0 ≤ s j) ∧
        1 ≤ (fun j ↦ intersection_cut_coeff
          (Fin.appendEquiv p q '' C) (Fin.appendEquiv p q xbar)
          (fun i ↦ Fin.appendEquiv p q (rays i)) j) ⬝ᵥ s :=
  mem_cutRegion_iff _ _ _ _

/-- For a common apex in the interior of `C1` and a common ray family, the mixed
intersection cut of a superset `C2` dominates that of `C1`. -/
theorem mixedCutRegion_antitone_of_subset {p q : ℕ}
    (xbar : MixedRealPoint p q)
    (rays : Fin k → MixedRealPoint p q)
    (C1 C2 : Set (MixedRealPoint p q))
    (hx1 : xbar ∈ interior C1)
    (hsubset : C1 ⊆ C2) :
    mixedCutRegion C2 xbar rays ⊆ mixedCutRegion C1 xbar rays := by
  have hflatInterior : Fin.appendEquiv p q xbar ∈ interior (Fin.appendEquiv p q '' C1) := by
    -- Concatenation is a homeomorphism, so it carries interior points to interior points.
    change (Fin.appendHomeomorph (X := ℝ) p q) xbar ∈
      interior ((Fin.appendHomeomorph (X := ℝ) p q) '' C1)
    rw [← (Fin.appendHomeomorph (X := ℝ) p q).image_interior C1]
    exact ⟨xbar, hx1, rfl⟩
  exact cutRegion_antitone_of_subset (Fin.appendEquiv p q xbar)
    (fun j ↦ Fin.appendEquiv p q (rays j)) hflatInterior (Set.image_mono hsubset)

/-- At an interior apex, nonnegative coefficients with cut value below `1` admit positive
ray lengths in `C` such that the sum of coefficients divided by those lengths is below `1`. -/
lemma existsAdmissibleParametersWithStrictWeightSum
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ)
    (hxbar_mem : xbar ∈ interior C)
    (hcoeffs_nonneg : ∀ j : Fin k, 0 ≤ coeffs j)
    (hcut_lt : intersection_cut_coeff C xbar rays ⬝ᵥ coeffs < 1) :
    ∃ t : Fin k → ℝ,
      (∀ j : Fin k, 0 < t j ∧ xbar + t j • rays j ∈ C) ∧
        ∑ j : Fin k, coeffs j / t j < 1 := by
  classical
  let cutSum : ℝ := intersection_cut_coeff C xbar rays ⬝ᵥ coeffs
  let η : ℝ := (1 - cutSum) / (2 * ((k : ℝ) + 1))
  let β : Fin k → ℝ := fun j ↦ coeffs j * intersection_cut_coeff C xbar rays j + η
  let s : Fin k → ℝ := fun j ↦ coeffs j / β j
  have hcutSum_lt_one : cutSum < 1 := by
    simpa [cutSum] using hcut_lt
  have hη_pos : 0 < η := by
    -- The strict cut slack provides a uniform positive margin to enlarge every denominator.
    have hslack_pos : 0 < 1 - cutSum := by
      linarith
    have hden_pos : 0 < 2 * ((k : ℝ) + 1) := by
      positivity
    exact div_pos hslack_pos hden_pos
  have hcoeff_nonneg_cut : ∀ j : Fin k, 0 ≤ coeffs j * intersection_cut_coeff C xbar rays j := by
    intro j
    have hcut_nonneg : 0 ≤ intersection_cut_coeff C xbar rays j := by
      rw [intersection_cut_coeff_eq_inv_ray_intersection_parameter]
      exact inv_nonneg.mpr ENNReal.toReal_nonneg
    exact mul_nonneg (hcoeffs_nonneg j) hcut_nonneg
  have hβ_pos : ∀ j : Fin k, 0 < β j := by
    intro j
    dsimp [β]
    linarith [hcoeff_nonneg_cut j, hη_pos]
  have hs_nonneg : ∀ j : Fin k, 0 ≤ s j := by
    intro j
    dsimp [s]
    exact div_nonneg (hcoeffs_nonneg j) (hβ_pos j).le
  have hs_lt_parameter :
      ∀ j : Fin k, ENNReal.ofReal (s j) < ray_intersection_parameter C xbar rays j := by
    intro j
    let α : ENNReal := ray_intersection_parameter C xbar rays j
    by_cases hα_top : α = ⊤
    · -- Infinite ray-intersection parameters dominate every finite real bound.
      change ENNReal.ofReal (s j) < α
      rw [hα_top]
      exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
    · -- In the finite case, the enlarged denominator makes `s j` strictly smaller than `α`.
      have hα_pos : 0 < α := by
        simpa [α] using ray_intersection_parameter_pos_of_mem_interior xbar rays hxbar_mem j
      have hα_toReal_pos : 0 < α.toReal := by
        exact ENNReal.toReal_pos_iff.mpr ⟨hα_pos, lt_top_iff_ne_top.mpr hα_top⟩
      have hβ_gt_cut :
          coeffs j * intersection_cut_coeff C xbar rays j < β j := by
        dsimp [β]
        exact lt_add_of_pos_right _ hη_pos
      have hdiv_lt : coeffs j / α.toReal < β j := by
        simpa [α, intersection_cut_coeff_eq_inv_ray_intersection_parameter, div_eq_mul_inv,
          mul_comm, mul_left_comm, mul_assoc] using hβ_gt_cut
      have hcoeff_lt : coeffs j < β j * α.toReal := by
        exact (div_lt_iff₀ hα_toReal_pos).mp hdiv_lt
      have hs_lt_toReal : s j < α.toReal := by
        exact (div_lt_iff₀ (hβ_pos j)).mpr <| by
          simpa [s, α, mul_comm, mul_left_comm, mul_assoc] using hcoeff_lt
      exact (ENNReal.ofReal_lt_iff_lt_toReal (hs_nonneg j) hα_top).mpr hs_lt_toReal
  have hexists :
      ∀ j : Fin k, ∃ t : ℝ, s j < t ∧ 0 ≤ t ∧ xbar + t • rays j ∈ C := by
    intro j
    exact existsAdmissibleRayParameterAbove C xbar rays j (hs_nonneg j) (hs_lt_parameter j)
  choose t ht_gt ht_nonneg ht_mem using hexists
  have hterm_lt : ∀ j : Fin k, coeffs j / t j < β j := by
    intro j
    have ht_pos : 0 < t j := lt_of_le_of_lt (hs_nonneg j) (ht_gt j)
    have hcoeff_lt : coeffs j < t j * β j := by
      exact (div_lt_iff₀ (hβ_pos j)).mp (ht_gt j)
    exact (div_lt_iff₀ ht_pos).mpr <| by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hcoeff_lt
  have hsum_le_beta : ∑ j : Fin k, coeffs j / t j ≤ ∑ j : Fin k, β j := by
    exact Finset.sum_le_sum fun j _ ↦ (hterm_lt j).le
  have hbeta_sum_eq : ∑ j : Fin k, β j = cutSum + ∑ _j : Fin k, η := by
    -- Expand the augmented denominators once, separating the original cut value from the slack.
    simp [β, cutSum, dotProduct, mul_comm, add_comm, Finset.sum_add_distrib]
  have heta_sum_le : ∑ _j : Fin k, η ≤ (1 - cutSum) / 2 := by
    have hmul_le : (k : ℝ) * η ≤ ((k : ℝ) + 1) * η := by
      nlinarith [show (0 : ℝ) ≤ η by exact le_of_lt hη_pos]
    calc
      ∑ _j : Fin k, η = (k : ℝ) * η := by
        simp
      _ ≤ ((k : ℝ) + 1) * η := hmul_le
      _ = (1 - cutSum) / 2 := by
        have hk1_ne : ((k : ℝ) + 1) ≠ 0 := by
          positivity
        calc
          ((k : ℝ) + 1) * η = ((k : ℝ) + 1) * ((1 - cutSum) / (2 * ((k : ℝ) + 1))) := by
            rfl
          _ = (1 - cutSum) / 2 := by
            field_simp [hk1_ne]
  have hbeta_sum_lt_one : ∑ j : Fin k, β j < 1 := by
    rw [hbeta_sum_eq]
    nlinarith [heta_sum_le, hcutSum_lt_one]
  refine ⟨t, ?_, ?_⟩
  · intro j
    -- Each chosen admissible parameter is strictly positive because it lies above the nonnegative
    -- lower bound `s j`.
    refine ⟨lt_of_le_of_lt (hs_nonneg j) (ht_gt j), ht_mem j⟩
  · exact lt_of_le_of_lt hsum_le_beta hbeta_sum_lt_one

/-- For nonzero ray lengths `t`, the corner point is the affine combination of the ray points
with weights `coeffs j / t j` and the apex with the remaining weight. -/
lemma cornerPoint_eq_weightedAdmissibleCombination
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs t : Fin k → ℝ)
    (ht_ne : ∀ j : Fin k, t j ≠ 0) :
    corner_point xbar rays coeffs =
      (1 - ∑ j : Fin k, coeffs j / t j) • xbar +
        ∑ j : Fin k, (coeffs j / t j) • (xbar + t j • rays j) := by
  ext i
  have hsum_xbar :
      ∑ j : Fin k, (coeffs j / t j) * xbar i = (∑ j : Fin k, coeffs j / t j) * xbar i := by
    simpa using
      (Finset.sum_mul Finset.univ (fun j : Fin k ↦ coeffs j / t j) (xbar i)).symm
  have hsum_rays :
      ∑ j : Fin k, (coeffs j / t j) * (t j * rays j i) = ∑ j : Fin k, coeffs j * rays j i := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    field_simp [ht_ne j]
  have hsum_expand :
      ∑ j : Fin k, (coeffs j / t j) * (xbar i + t j * rays j i) =
        ∑ j : Fin k, ((coeffs j / t j) * xbar i + (coeffs j / t j) * (t j * rays j i)) := by
    simp only [mul_add]
  calc
    corner_point xbar rays coeffs i = xbar i + ∑ j : Fin k, coeffs j * rays j i := by
      simp [corner_point_def]
    _ = (1 - ∑ j : Fin k, coeffs j / t j) * xbar i +
        ((∑ j : Fin k, coeffs j / t j) * xbar i + ∑ j : Fin k, coeffs j * rays j i) := by
          ring
    _ = (1 - ∑ j : Fin k, coeffs j / t j) * xbar i +
        (∑ j : Fin k, (coeffs j / t j) * xbar i +
          ∑ j : Fin k, (coeffs j / t j) * (t j * rays j i)) := by
          rw [hsum_xbar, hsum_rays]
    _ = (1 - ∑ j : Fin k, coeffs j / t j) * xbar i +
        ∑ j : Fin k, ((coeffs j / t j) * xbar i + (coeffs j / t j) * (t j * rays j i)) := by
          rw [← Finset.sum_add_distrib]
    _ = (1 - ∑ j : Fin k, coeffs j / t j) * xbar i +
        ∑ j : Fin k, (coeffs j / t j) * (xbar i + t j * rays j i) := by
          exact congrArg (fun y : ℝ ↦ (1 - ∑ j : Fin k, coeffs j / t j) * xbar i + y)
            hsum_expand.symm
    _ = ((1 - ∑ j : Fin k, coeffs j / t j) • xbar +
        ∑ j : Fin k, (coeffs j / t j) • (xbar + t j • rays j)) i := by
          simpa using congrArg
            (fun y : ℝ ↦ (1 - ∑ j : Fin k, coeffs j / t j) * xbar i + y) hsum_expand

/-- A convex combination of points of `C` with one strictly positive
weight on the interior anchor `xbar` remains in `interior C`. -/
lemma weightedCombination_memInterior_of_sum_lt_one
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (μ : Fin k → ℝ)
    (z : Fin k → Fin n → ℝ)
    (hμ_nonneg : ∀ j : Fin k, 0 ≤ μ j)
    (hμ_sum_lt_one : ∑ j : Fin k, μ j < 1)
    (hz_mem : ∀ j : Fin k, z j ∈ C) :
    (1 - ∑ j : Fin k, μ j) • xbar + ∑ j : Fin k, μ j • z j ∈ interior C := by
  let σ : ℝ := ∑ j : Fin k, μ j
  have hσ_nonneg : 0 ≤ σ := by
    dsimp [σ]
    exact Finset.sum_nonneg fun j _ ↦ hμ_nonneg j
  by_cases hσ_zero : σ = 0
  · -- When the external weights vanish, the affine combination is just the interior point `xbar`.
    have hμ_zero_fun : μ = 0 := by
      exact (Fintype.sum_eq_zero_iff_of_nonneg hμ_nonneg).mp hσ_zero
    have hμ_zero : ∀ j : Fin k, μ j = 0 := by
      intro j
      simpa using congr_fun hμ_zero_fun j
    have hsum_zero : ∑ j : Fin k, μ j • z j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      simp [hμ_zero j]
    have hcollapse :
        (1 - ∑ j : Fin k, μ j) • xbar + ∑ j : Fin k, μ j • z j = xbar := by
      simp [σ, hσ_zero, hsum_zero]
    rw [hcollapse]
    exact hxbar_mem
  · -- Otherwise, normalize the outer finite sum to a point of `C` and combine it with `xbar`.
    have hσ_ne : 0 ≠ σ := by
      simpa [eq_comm] using hσ_zero
    have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nonneg hσ_ne
    have hcenter_mem : (Finset.univ : Finset (Fin k)).centerMass μ z ∈ C := by
      simpa [σ] using
        hC_convex.centerMass_mem
          (fun j _ ↦ hμ_nonneg j)
          (by simpa [σ] using hσ_pos)
          (fun j _ ↦ hz_mem j)
    have hrewrite :
        (1 - ∑ j : Fin k, μ j) • xbar + ∑ j : Fin k, μ j • z j =
          (1 - σ) • xbar + σ • (Finset.univ : Finset (Fin k)).centerMass μ z := by
      rw [Finset.centerMass]
      simp [σ, hσ_pos.ne']
    rw [hrewrite]
    refine hC_convex.combo_interior_self_mem_interior hxbar_mem hcenter_mem ?_ hσ_nonneg ?_
    · simpa [σ] using sub_pos.mpr hμ_sum_lt_one
    · ring

/-- For a convex set with an interior apex, a nonnegative ray-coordinate vector with cut
value below `1` evaluates to a point in the interior. -/
theorem corner_point_mem_interior_of_cut_lt_one
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (coeffs : Fin k → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hcoeffs_nonneg : ∀ j : Fin k, 0 ≤ coeffs j)
    (hcut_lt : intersection_cut_coeff C xbar rays ⬝ᵥ coeffs < 1) :
    corner_point xbar rays coeffs ∈ interior C := by
  rcases existsAdmissibleParametersWithStrictWeightSum
      C xbar rays coeffs hxbar_mem hcoeffs_nonneg hcut_lt with
    ⟨t, ht, hweight_sum_lt_one⟩
  have ht_pos : ∀ j : Fin k, 0 < t j := fun j ↦ (ht j).1
  have ht_mem : ∀ j : Fin k, xbar + t j • rays j ∈ C := fun j ↦ (ht j).2
  rw [cornerPoint_eq_weightedAdmissibleCombination xbar rays coeffs t
    (fun j ↦ ne_of_gt (ht_pos j))]
  refine weightedCombination_memInterior_of_sum_lt_one
    C xbar hC_convex hxbar_mem
    (fun j : Fin k ↦ coeffs j / t j)
    (fun j : Fin k ↦ xbar + t j • rays j) ?_ hweight_sum_lt_one ht_mem
  -- The normalized weights are nonnegative because both the coefficients and the chosen
  -- admissible parameters are nonnegative.
  intro j
  exact div_nonneg (hcoeffs_nonneg j) (ht_pos j).le

/-- For a convex set with an interior apex, a point represented by nonnegative ray
coefficients and lying outside the interior has intersection-cut value at least one. -/
lemma one_le_cut_of_cornerPoint_not_mem_interior
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    {coeffs : Fin k → ℝ}
    (hcoeffs_nonneg : ∀ j : Fin k, 0 ≤ coeffs j)
    (hnot_mem : corner_point xbar rays coeffs ∉ interior C) :
    1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs :=
  le_of_not_gt fun hcut_lt ↦ hnot_mem
    (corner_point_mem_interior_of_cut_lt_one C xbar rays coeffs
      hC_convex hxbar_mem hcoeffs_nonneg hcut_lt)

/-- Let `C ⊆ ℝ^n` be a closed convex set whose interior contains `xbar` but no point
in `ℤ^p × ℝ^(n - p)`. Then the intersection cut defined by `C`, expressed by the reciprocals of
the ray-intersection parameters of the rays of the corner polyhedron, is a valid inequality for
that corner polyhedron. -/
theorem intersection_cut_valid_for_corner_polyhedron
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixedIntegerPrefixLattice hpn)) :
    ∀ ⦃coeffs : Fin k → ℝ⦄,
      coeffs ∈ corner_polyhedron hpn xbar rays →
        1 ≤ intersection_cut_coeff C xbar rays ⬝ᵥ coeffs := by
  let _ := hC_closed
  intro coeffs hcoeffs_mem
  rcases (mem_corner_polyhedron_iff hpn xbar rays coeffs).mp hcoeffs_mem with
    ⟨hcoeffs_nonneg, hcorner_mem⟩
  by_contra hcut_valid
  have hcut_lt : intersection_cut_coeff C xbar rays ⬝ᵥ coeffs < 1 := by
    exact lt_of_not_ge hcut_valid
  have hcorner_interior :=
    corner_point_mem_interior_of_cut_lt_one C xbar rays coeffs
      hC_convex hxbar_mem hcoeffs_nonneg hcut_lt
  -- The violated cut would place a mixed-integer corner point inside `interior C`, contradicting
  -- the lattice-freeness assumption.
  exact (Set.disjoint_left.mp hC_lattice_free) hcorner_interior hcorner_mem

/-- Let `C` be closed and convex, with `xbar` in its interior and its interior disjoint from
the mixed-integer prefix lattice. The dot product of any feasible corner-polyhedron coefficients
with the gauges of the rays in `C` translated by `-xbar` is at least one. -/
theorem intersection_cut_valid_for_corner_polyhedron_gauge
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixedIntegerPrefixLattice hpn)) :
    ∀ ⦃coeffs : Fin k → ℝ⦄,
      coeffs ∈ corner_polyhedron hpn xbar rays →
        1 ≤ (fun j ↦ gauge {r : Fin n → ℝ | xbar + r ∈ C} (rays j)) ⬝ᵥ coeffs := by
  intro coeffs hcoeffs
  have hGauge :
      intersection_cut_coeff C xbar rays =
        fun j ↦ gauge {r : Fin n → ℝ | xbar + r ∈ C} (rays j) := by
    -- The coefficient vector agrees pointwise with the translated-set gauge.
    funext j
    exact intersection_cut_coeff_eq_gauge_translated_set C xbar rays j
  -- Rewrite the valid intersection cut in terms of the gauge.
  simpa [hGauge] using
    (intersection_cut_valid_for_corner_polyhedron
      hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free hcoeffs)

/-- For a closed convex set with a mixed-integer-lattice-free interior containing the apex,
the negated intersection-cut coefficients give a valid upper bound of `-1` on the corner
polyhedron in ray coordinates. -/
theorem intersection_cut_valid_for_corner_polyhedron_is_valid_inequality
    (hpn : p ≤ n)
    (C : Set (Fin n → ℝ))
    (xbar : Fin n → ℝ)
    (rays : Fin k → Fin n → ℝ)
    (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C)
    (hxbar_mem : xbar ∈ interior C)
    (hC_lattice_free : Disjoint (interior C) (mixedIntegerPrefixLattice hpn)) :
    is_valid_inequality
      (corner_polyhedron hpn xbar rays)
      (-intersection_cut_coeff C xbar rays)
      (-1) := by
  exact valid_ge_inequality_iff_is_valid_inequality_neg.mp
    (intersection_cut_valid_for_corner_polyhedron
      hpn C xbar rays hC_closed hC_convex hxbar_mem hC_lattice_free)

/-- The cone with apex `b` generated by the two given rays. -/
@[expose] def twoRayCone
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {x | ∃ y : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ y j) ∧ x = corner_point b rays y}

/-- Membership in `twoRayCone b rays` means that the point is obtained from the
apex by a nonnegative combination of the two rays. -/
theorem memTwoRayConeIff
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ twoRayCone b rays ↔
      ∃ y : Fin 2 → ℝ, (∀ j : Fin 2, 0 ≤ y j) ∧ x = corner_point b rays y :=
  Iff.rfl

/-- A point belongs to the two-ray ambient corner polyhedron exactly when it is a lattice point
obtained from `b` by a nonnegative combination of the two rays. -/
theorem memAmbientCornerPolyhedronTwoRayIff
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ ambient_corner_polyhedron (le_rfl : 2 ≤ 2) b rays ↔
      ∃ y : Fin 2 → ℝ,
        (∀ j : Fin 2, 0 ≤ y j) ∧
          x = corner_point b rays y ∧
            x ∈ mixedIntegerPrefixLattice (le_rfl : 2 ≤ 2) := by
  rw [mem_ambient_corner_polyhedron_iff]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [mem_corner_polyhedron_iff] at hy
    exact ⟨y, hy.1, hxy.symm, by simpa [hxy] using hy.2⟩
  · rintro ⟨y, hy_nonneg, hxy, hx_int⟩
    refine ⟨y, ?_, hxy.symm⟩
    rw [mem_corner_polyhedron_iff]
    exact ⟨hy_nonneg, by simpa [hxy] using hx_int⟩

/-- The boundary point at parameter `α j` on the translated direction `rays j` from the apex `b`. -/
@[expose] def rayBoundaryPoint
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (j : Fin 2) : Fin 2 → ℝ :=
  b + α j • rays j

/-- `rayBoundaryPoint b rays α j` is the translated ray point `b + αⱼ rʲ`. -/
theorem rayBoundaryPointDef
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (j : Fin 2) :
    rayBoundaryPoint b rays α j = b + α j • rays j :=
  rfl

/-- The two-variable intersection cut `y₁ / α₁ + y₂ / α₂ ≥ 1` attached to the boundary
intersection parameters `α₁`, `α₂`. -/
@[expose] def twoRayCutRegion
    (α : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  {y | (∀ j : Fin 2, 0 ≤ y j) ∧ 1 ≤ ∑ j : Fin 2, y j / α j}

/-- Membership in `twoRayCutRegion α` is the nonnegativity of the ray variables
together with the inequality `y₁ / α₁ + y₂ / α₂ ≥ 1`. -/
theorem memTwoRayCutRegionIff
    (α : Fin 2 → ℝ)
    (y : Fin 2 → ℝ) :
    y ∈ twoRayCutRegion α ↔
      (∀ j : Fin 2, 0 ≤ y j) ∧ 1 ≤ ∑ j : Fin 2, y j / α j :=
  Iff.rfl

/-- The line through the two boundary intersection points `p¹ = b + α₁ r¹` and
`p² = b + α₂ r²`. -/
@[expose] def twoRayCutLine
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ) :
    Set (Fin 2 → ℝ) :=
  Set.range fun t : ℝ ↦
    (1 - t) • rayBoundaryPoint b rays α 0 + t • rayBoundaryPoint b rays α 1

/-- Membership in `twoRayCutLine b rays α` means belonging to the affine line through the
two boundary intersection points on the rays. -/
theorem memTwoRayCutLineIff
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (x : Fin 2 → ℝ) :
    x ∈ twoRayCutLine b rays α ↔
      ∃ t : ℝ,
        x =
          (1 - t) • rayBoundaryPoint b rays α 0 +
            t • rayBoundaryPoint b rays α 1 := by
  simp [twoRayCutLine, eq_comm]

/-- The linear relaxation projects onto the cone with apex `b` generated by the two rays, via
the image of the nonnegative coefficient orthant under the corner map. -/
theorem orthantImage_eq_twoRayCone
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ) :
    corner_point b rays '' {y : Fin 2 → ℝ | ∀ j : Fin 2, 0 ≤ y j} =
      twoRayCone b rays := by
  ext x
  rw [memTwoRayConeIff]
  constructor
  · rintro ⟨y, hy_nonneg, rfl⟩
    exact ⟨y, hy_nonneg, rfl⟩
  · rintro ⟨y, hy_nonneg, rfl⟩
    exact ⟨y, hy_nonneg, rfl⟩

/-- The ambient mixed-integer feasible set consists exactly of the full-prefix lattice points
in the cone with apex `b` generated by the two rays. -/
theorem ambientCornerPolyhedron_eq_twoRayCone_inter_lattice
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ) :
    ambient_corner_polyhedron (le_rfl : 2 ≤ 2) b rays =
      twoRayCone b rays ∩
        mixedIntegerPrefixLattice (le_rfl : 2 ≤ 2) := by
  ext x
  rw [memAmbientCornerPolyhedronTwoRayIff, Set.mem_inter_iff, memTwoRayConeIff]
  constructor
  · rintro ⟨y, hy_nonneg, hxy, hx_int⟩
    exact ⟨⟨y, hy_nonneg, hxy⟩, hx_int⟩
  · rintro ⟨⟨y, hy_nonneg, hxy⟩, hx_int⟩
    exact ⟨y, hy_nonneg, hxy, hx_int⟩

/-- An affine combination of the two boundary points equals the apex plus the corresponding
weighted rays. -/
theorem twoRayBoundaryCombination_eq
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (t : ℝ) :
    (1 - t) • rayBoundaryPoint b rays α 0 +
        t • rayBoundaryPoint b rays α 1 =
      b + ((1 - t) * α 0) • rays 0 + (t * α 1) • rays 1 := by
  -- Expand both boundary points and verify the affine identity coordinatewise.
  ext i
  simp [rayBoundaryPointDef]
  ring

/-- For positive parameters `α`, if `y 0 / α 0 + y 1 / α 1 = 1`, the corner point with
coefficients `y` lies on the affine line through the two ray boundary points. -/
theorem cornerPoint_mem_twoRayCutLine_of_cut_eq_one
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α y : Fin 2 → ℝ)
    (hα : ∀ j : Fin 2, 0 < α j)
    (hy_eq : y 0 / α 0 + y 1 / α 1 = 1) :
    b + ∑ j : Fin 2, y j • rays j ∈ twoRayCutLine b rays α := by
  rw [← corner_point_def, memTwoRayCutLineIff]
  refine ⟨y 1 / α 1, ?_⟩
  have hweight : y 0 / α 0 = 1 - y 1 / α 1 := by linarith
  rw [cornerPoint_eq_weightedAdmissibleCombination b rays y α (fun j ↦ (hα j).ne')]
  simp only [Fin.sum_univ_two, hy_eq, sub_self, zero_smul, zero_add, rayBoundaryPointDef]
  rw [hweight]

/-- Subtracting the apex from the indexed boundary point gives the scaled ray `α j • rays j`. -/
theorem rayBoundaryPoint_sub_apex
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (j : Fin 2) :
    rayBoundaryPoint b rays α j - b = α j • rays j := by
  -- Cancel the common apex term before taking norms.
  ext i
  simp [rayBoundaryPointDef]

/-- For a nonnegative parameter `α j`, the norm of the boundary displacement is `α j` times
the norm of the indexed ray. -/
theorem norm_rayBoundaryPoint_sub_apex
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (j : Fin 2)
    (hαj : 0 ≤ α j) :
    ‖rayBoundaryPoint b rays α j - b‖ = α j * ‖rays j‖ := by
  -- Move to the pure ray displacement and evaluate the scalar norm exactly.
  rw [rayBoundaryPoint_sub_apex, norm_smul, Real.norm_of_nonneg hαj]

/-- For nonnegative parameters and nonzero rays, the indexed ray parameter is the ratio of
the norm of the boundary displacement to the norm of the ray. -/
theorem rayParameter_eq_norm_ratio
    (b : Fin 2 → ℝ)
    (rays : Fin 2 → Fin 2 → ℝ)
    (α : Fin 2 → ℝ)
    (hα : ∀ j : Fin 2, 0 ≤ α j)
    (hr : ∀ j : Fin 2, rays j ≠ 0)
    (j : Fin 2) :
    α j = ‖rayBoundaryPoint b rays α j - b‖ / ‖rays j‖ := by
  have hnorm : 0 < ‖rays j‖ := norm_pos_iff.mpr (hr j)
  -- Normalize the numerator first, then cancel the positive ray norm.
  calc
    α j = (α j * ‖rays j‖) / ‖rays j‖ := by
      rw [mul_div_assoc, div_self hnorm.ne', mul_one]
    _ = ‖rayBoundaryPoint b rays α j - b‖ / ‖rays j‖ := by
      rw [← norm_rayBoundaryPoint_sub_apex b rays α j (hα j)]

end IntersectionCut

end
