/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Geometry.Convex.Cone.Nonempty
import ReasLib.Analysis.Convex.HyperplaneSeparation
public import ReasLib.Analysis.Order.PositiveOrthant
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.Simplex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Order.Bounds.Image
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Convexity and separation for coordinate orthants

The nonnegative and strictly positive orthants are nonempty convex cones.
On the positive orthant, a coordinatewise monotone function is bounded
above on bounded subsets. The module also describes the intrinsic interior
of the nonnegative orthant in Euclidean coordinates and proves local
simpliciality.

Bounds on a linear functional over the open negative orthant force
nonnegative coefficients. Separating this orthant from a nonempty convex
coordinatewise upper set that excludes the origin yields a nonzero
nonnegative supporting normal.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 2, 10, and 21.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

@[expose] public section

/-- The nonnegative orthant is closed under addition. -/
lemma nonnegativeOrthant_add_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ y ∈ Set.Ici (0 : Fin n → ℝ), x + y ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx y hy
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx hy ⊢
  intro i
  exact add_nonneg (hx i) (hy i)

/-- The nonnegative orthant is closed under positive scalar multiplication. -/
lemma nonnegativeOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ Set.Ici (0 : Fin n → ℝ), ∀ t : Real, 0 < t → t • x ∈ Set.Ici (0 : Fin n → ℝ) := by
  intro x hx t ht
  simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply] at hx ⊢
  intro i
  have : 0 ≤ t * x i := mul_nonneg (le_of_lt ht) (hx i)
  simpa [smul_eq_mul] using this

/-- The positive orthant is closed under addition. -/
lemma positiveOrthant_add_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ y ∈ positiveOrthant n, x + y ∈ positiveOrthant n := by
  intro x hx y hy
  simp only [mem_positiveOrthant_iff] at hx hy ⊢
  intro i
  exact add_pos (hx i) (hy i)

/-- The positive orthant is closed under positive scalar multiplication. -/
lemma positiveOrthant_pos_smul_mem (n : Nat) :
    ∀ x ∈ positiveOrthant n, ∀ t : Real, 0 < t → t • x ∈ positiveOrthant n := by
  intro x hx t ht
  simp only [mem_positiveOrthant_iff] at hx ⊢
  intro i
  have : 0 < t * x i := mul_pos ht (hx i)
  simpa [smul_eq_mul] using this

/-- The non-negative orthant and the positive orthant of `Real^n`
are convex cones. -/
theorem orthants_isConvexCone (n : Nat) :
    IsConvexCone n (Set.Ici (0 : Fin n → ℝ)) ∧ IsConvexCone n (positiveOrthant n) := by
  refine ⟨?_, ?_⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (Set.Ici (0 : Fin n → ℝ))).2 ?_
    exact ⟨nonnegativeOrthant_add_mem n, nonnegativeOrthant_pos_smul_mem n⟩
  · refine (isConvexCone_iff_add_closed_and_pos_smul_closed n (positiveOrthant n)).2 ?_
    exact ⟨positiveOrthant_add_mem n, positiveOrthant_pos_smul_mem n⟩

section

variable {n : ℕ}

/-- The nonnegative orthant is the carrier of the bundled positive cone. -/
theorem nonnegativeOrthant_eq_positive :
    ({x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} : Set (Fin n → ℝ)) =
      (ConvexCone.positive ℝ (Fin n → ℝ) : Set (Fin n → ℝ)) := by
  ext x
  change (∀ i : Fin n, 0 ≤ x i) ↔ x ∈ ConvexCone.positive ℝ (Fin n → ℝ)
  simpa only [Pi.le_def, Pi.zero_apply] using
    (ConvexCone.mem_positive (R := ℝ) (M := Fin n → ℝ) (x := x)).symm

/-- The nonnegative orthant is a nonempty convex cone containing the zero vector. -/
theorem isNonemptyConvexCone_nonnegativeOrthant :
    Set.IsNonemptyConvexCone ℝ ({x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i} : Set (Fin n → ℝ)) := by
  rw [nonnegativeOrthant_eq_positive]
  exact ConvexCone.toIsNonemptyConvexCone ⟨0, ConvexCone.mem_positive.2 le_rfl⟩

/-- The strict positive orthant is a nonempty convex cone containing the constant-one vector. -/
theorem isNonemptyConvexCone_positiveOrthant :
    Set.IsNonemptyConvexCone ℝ ({x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} : Set (Fin n → ℝ)) := by
  have horthant : ({x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} : Set (Fin n → ℝ)) =
      positiveOrthant n :=
    Set.ext fun _ => (mem_positiveOrthant_iff n).symm
  rw [horthant]
  refine Set.isNonemptyConvexCone_iff.2 ⟨⟨⟨fun _ => 1, ?_⟩, ?_⟩, ?_⟩
  · exact (mem_positiveOrthant_iff n).2 fun _ => zero_lt_one
  · intro a ha x hx
    exact positiveOrthant_pos_smul_mem n x hx a ha
  · intro x y hx hy
    exact positiveOrthant_add_mem n x hx y hy

end

open scoped BigOperators

/-- Boundedness above on bounded subsets of the positive orthant, from coordinatewise monotonicity. -/
lemma MonotoneOn.bddAbove_image_positiveOrthant {n : ℕ}
    {f : (Fin n → Real) → Real} (hfmono : MonotoneOn f (positiveOrthant n))
    {s : Set (Fin n → Real)} (hs : s ⊆ (positiveOrthant n))
    (hsbdd : Bornology.IsBounded s) :
    BddAbove (f '' s) := by
  classical
  rcases hsbdd.subset_closedBall (0 : Fin n → Real) with ⟨R, hR⟩
  have hmaxpos : 0 < max R 1 := by
    exact lt_of_lt_of_le (by norm_num : (0 : Real) < 1) (le_max_right R 1)
  apply hfmono.map_bddAbove hs
  refine ⟨fun _ => max R 1, ?_, (mem_positiveOrthant_iff n).mpr (fun _ => hmaxpos)⟩
  intro x hx i
  have hxpos := (mem_positiveOrthant_iff n).mp (hs hx)
  have hxball : x ∈ Metric.closedBall (0 : Fin n → Real) R := hR hx
  have hxnorm : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxball
  have hxi_norm : ‖x i‖ ≤ R := le_trans (norm_le_pi_norm (f := x) i) hxnorm
  have hxi_abs : |x i| ≤ R := by
    simpa [Real.norm_eq_abs] using hxi_norm
  have hxi_le : x i ≤ R := by
    simpa [abs_of_pos (hxpos i)] using hxi_abs
  exact le_trans hxi_le (le_max_left R 1)

/-- The relative interior of the nonnegative orthant in `EuclideanSpace` is the positive orthant. -/
lemma intrinsicInterior_preimage_nonnegativeOrthant {n : ℕ} :
    let C : Set (Fin n → Real) := {y : Fin n → Real | ∀ i, 0 ≤ y i}
    let CE : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C
    intrinsicInterior ℝ CE =
      {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
  classical
  intro C CE
  let e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
  have hcoe :
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) = fun x => e x := by
    funext x
    simp [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
  have hCE' : CE = e ⁻¹' C := by
    ext x
    simp [CE, hcoe]
  have hCpi :
      C = (Set.univ : Set (Fin n)).pi (fun _ : Fin n => Set.Ici (0 : Real)) := by
    ext y
    simp [C, Set.pi]
  have hIntC : interior C = {y : Fin n → Real | ∀ i, 0 < y i} := by
    have hIntC' :
        interior C =
          (Set.univ : Set (Fin n)).pi (fun _ : Fin n => interior (Set.Ici (0 : Real))) := by
      simpa [hCpi] using
        (interior_pi_set (I := (Set.univ : Set (Fin n)))
          (hI := (Set.finite_univ : (Set.univ : Set (Fin n)).Finite))
          (s := fun _ : Fin n => Set.Ici (0 : Real)))
    ext y
    simp [hIntC', Set.pi]
  have hIntCE : interior CE = {x : EuclideanSpace Real (Fin n) | ∀ i, 0 < (x : Fin n → Real) i} := by
    have hinter :
        interior (e ⁻¹' C) = e ⁻¹' interior C := by
      simpa using (Homeomorph.preimage_interior (e.toHomeomorph) C).symm
    ext x
    constructor
    · intro hx
      have hx' : x ∈ e ⁻¹' interior C := by
        have : x ∈ interior (e ⁻¹' C) := by simpa [hCE'] using hx
        simpa [hinter] using this
      have : e x ∈ interior C := hx'
      have hxpos : ∀ i, 0 < (e x) i := by
        simpa [hIntC] using this
      intro i
      simpa [hcoe] using hxpos i
    · intro hxpos
      have hxpos' : ∀ i, 0 < (e x) i := by
        intro i
        simpa [hcoe] using hxpos i
      have : e x ∈ interior C := by
        simpa [hIntC] using hxpos'
      have : x ∈ e ⁻¹' interior C := this
      have : x ∈ interior (e ⁻¹' C) := by simpa [hinter] using this
      simpa [hCE'] using this
  -- `CE` is full-dimensional (its affine span is all of `ℝ^n`), hence `ri CE = interior CE`.
  have hCconv : Convex ℝ C := by
    simpa [hCpi] using
      (convex_pi (s := (Set.univ : Set (Fin n))) (t := fun _ : Fin n => Set.Ici (0 : Real))
        (by intro _ _; exact convex_Ici (0 : Real)))
  have hCEconv : Convex ℝ CE := by
    simpa [hCE'] using hCconv.linear_preimage e.toLinearMap
  have hIntCEne : (interior CE).Nonempty := by
    refine ⟨e.symm (fun _ : Fin n => (1 : Real)), ?_⟩
    have hxpos : ∀ i : Fin n, 0 < ((fun _ : Fin n => (1 : Real)) i) := by
      intro i; norm_num
    have : ∀ i, 0 < ((e.symm (fun _ : Fin n => (1 : Real)) : EuclideanSpace Real (Fin n)) : Fin n → Real) i := by
      intro i
      have hsymm :
          ((e.symm (fun _ : Fin n => (1 : Real)) : EuclideanSpace Real (Fin n)) : Fin n → Real) =
            (fun _ : Fin n => (1 : Real)) := by
        calc
          ((e.symm (fun _ : Fin n => (1 : Real)) : EuclideanSpace Real (Fin n)) : Fin n → Real) =
              e (e.symm (fun _ : Fin n => (1 : Real))) := by
                simpa using congrArg (fun f => f (e.symm (fun _ : Fin n => (1 : Real)))) hcoe
          _ = (fun _ : Fin n => (1 : Real)) := e.apply_symm_apply _
      simp [hsymm]
    simpa [hIntCE] using this
  have hIntHullCEne : (interior (convexHull ℝ CE)).Nonempty := by
    have hHull : convexHull ℝ CE = CE := hCEconv.convexHull_eq
    simpa [hHull] using hIntCEne
  have hAffTop : affineSpan ℝ CE = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior hIntHullCEne
  have hAff : (affineSpan Real CE : Set (EuclideanSpace Real (Fin n))) = Set.univ := by
    simp [hAffTop]
  have hri : euclideanRelativeInterior n CE = interior CE :=
    euclideanRelativeInterior_eq_interior_of_affineSpan_eq_univ n CE hAff
  rw [← euclideanRelativeInterior_eq_intrinsicInterior, hri, hIntCE]

/-- The nonnegative orthant is locally simplicial. -/
lemma Set.locallySimplicial_nonnegativeOrthant {n : ℕ} :
    Set.LocallySimplicial n (Set.Ici (0 : Fin n → ℝ)) := by
  change Set.LocallySimplicial n {y : Fin n → Real | ∀ i, 0 ≤ y i}
  classical
  intro x hx
  set C : Set (Fin n → Real) := {y : Fin n → Real | ∀ i, 0 ≤ y i}
  have hCconv : Convex ℝ C := by
    have hC :
        C = (Set.univ : Set (Fin n)).pi (fun _ : Fin n => Set.Ici (0 : Real)) := by
      ext y
      simp [C, Set.pi]
    simpa [hC] using
      (convex_pi (s := (Set.univ : Set (Fin n))) (t := fun _ : Fin n => Set.Ici (0 : Real))
        (by intro _ _; exact convex_Ici (0 : Real)))
  -- A convenient neighborhood in which all coordinates are bounded above.
  set U : Set (Fin n → Real) := {y : Fin n → Real | ∀ i, y i < x i + 1}
  have hUopen : IsOpen U := by
    have hU : U = ⋂ i : Fin n, {y : Fin n → Real | y i < x i + 1} := by
      ext y
      simp [U]
    rw [hU]
    refine isOpen_iInter_of_finite ?_
    intro i
    simpa [Set.preimage] using (isOpen_Iio.preimage (continuous_apply i))
  have hxU : x ∈ U := by
    intro i
    linarith
  have hUnhds : U ∈ nhds x := hUopen.mem_nhds hxU
  -- Choose a large simplex inside the orthant containing `U ∩ C`.
  let M : Real := (∑ i : Fin n, (x i + 1)) + 1
  have hMpos : 0 < M := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, (x i + 1) := by
      refine Finset.sum_nonneg ?_
      intro i hi
      have hx0 : 0 ≤ x i := by
        have : x ∈ C := by simpa [C] using hx
        exact this i
      linarith
    have : 0 < (∑ i : Fin n, (x i + 1)) + 1 := by linarith
    simpa [M] using this
  have hM0 : M ≠ 0 := ne_of_gt hMpos
  let b : Fin (n + 1) → Fin n → Real := Fin.cases 0 (fun i : Fin n => Pi.single i M)
  let P : Set (Fin n → Real) := convexHull Real (Set.range b)
  have hbC : Set.range b ⊆ C := by
    rintro y ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero =>
        intro j
        simp [b]
    | succ i =>
        intro j
        by_cases hji : j = i
        · subst j
          have : 0 ≤ M := le_of_lt hMpos
          simp [b, Pi.single, this]
        · simp [b, Pi.single, hji]
  have hPsub : P ⊆ C := by
    exact convexHull_min hbC hCconv
  have hUCsubP : U ∩ C ⊆ P := by
    intro y hy
    have hyU : y ∈ U := hy.1
    have hyC : y ∈ C := hy.2
    have hy0 : ∀ i, 0 ≤ y i := hyC
    have hy_le : ∀ i, y i ≤ x i + 1 := fun i => le_of_lt (hyU i)
    have hsum_le :
        (∑ i : Fin n, y i) ≤ M := by
      have hsum_le' :
          (∑ i : Fin n, y i) ≤ ∑ i : Fin n, (x i + 1) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hy_le i
      have hsum_leM : (∑ i : Fin n, (x i + 1)) ≤ M := by
        dsimp [M]
        linarith
      exact le_trans hsum_le' hsum_leM
    simpa [P, b] using
      (mem_convexHull_zero_piSingle_of_nonneg_sum_le (n := n) (M := M) hMpos
        (y := y) hy0 hsum_le)
  refine ⟨({P} : Set (Set (Fin n → Real))), U, Set.finite_singleton P, hUnhds, ?_, ?_⟩
  · intro Q hQ
    have hQ' : Q = P := by simpa using hQ
    subst hQ'
    refine ⟨n, ?_, hPsub⟩
    simpa [P, b] using (isSimplex_convexHull_zero_piSingle (n := n) (M := M) hM0)
  · -- `U ∩ P = U ∩ C` since `U ∩ C ⊆ P ⊆ C`.
    have hUPsub : U ∩ P ⊆ U ∩ C := by
      intro y hy
      exact ⟨hy.1, hPsub hy.2⟩
    have hUCsub : U ∩ C ⊆ U ∩ P := by
      intro y hy
      exact ⟨hy.1, hUCsubP hy⟩
    have hEq : U ∩ P = U ∩ C := Set.Subset.antisymm hUPsub hUCsub
    simp [hEq]

open scoped Matrix

/-- The open negative orthant, consisting of vectors with all coordinates strictly negative,
is nonempty and convex. -/
theorem nonempty_convex_openNegativeOrthant (I : Type*) :
    Set.Nonempty {u : I → ℝ | ∀ i, u i < 0} ∧
      Convex ℝ {u : I → ℝ | ∀ i, u i < 0} := by
  refine ⟨⟨fun _ => -1, fun _ => neg_one_lt_zero⟩, ?_⟩
  have h : Convex ℝ ((Set.univ : Set I).pi fun _ => Set.Iio (0 : ℝ)) :=
    convex_pi fun _ _ => convex_Iio _
  simpa [Set.pi] using h

/-- An upper bound on all points of the open negative orthant forces
nonnegativity of the linear functional’s coefficients. -/
theorem nonneg_coefficients_of_le_on_openNegativeOrthant {m : ℕ}
    (b : Fin m → ℝ) (β : ℝ)
    (hO_upper : ∀ x : Fin m → ℝ, (∀ i, x i < 0) → x ⬝ᵥ b ≤ β) :
    ∀ i : Fin m, 0 ≤ b i := by
  intro i
  -- Vary a single coordinate to test its coefficient.
  by_contra hbi_nonneg
  have hbi_neg : b i < 0 := lt_of_not_ge hbi_nonneg
  have hb_i_ne : b i ≠ 0 := ne_of_lt hbi_neg
  let s : ℝ := (fun _ : Fin m => (-1 : ℝ)) ⬝ᵥ b
  let A : ℝ := |β - s + 1| + 1
  let t : ℝ := 1 - A / (b i)
  let o : Fin m → ℝ := fun j => if j = i then -t else (-1 : ℝ)
  have hA_pos : 0 < A := by
    have habs_nonneg : 0 ≤ |β - s + 1| := abs_nonneg (β - s + 1)
    linarith
  have ht_pos : 0 < t := by
    have hdiv_neg : A / (b i) < 0 := div_neg_of_pos_of_neg hA_pos hbi_neg
    linarith [show t = 1 - A / (b i) by rfl]
  have ho_mem : ∀ j, o j < 0 := by
    intro j
    by_cases hj : j = i
    · simp [o, hj, ht_pos]
    · simp [o, hj]
  have ho_le : o ⬝ᵥ b ≤ β := hO_upper o ho_mem
  have hodecomp : o = (fun _ : Fin m => (-1 : ℝ)) + Pi.single i (1 - t) := by
    funext j
    by_cases hj : j = i
    · subst hj
      have haux : (-t : ℝ) = (-1 : ℝ) + (1 - t) := by ring
      simpa [o] using haux
    · simp [o, hj]
  have ho_dot : o ⬝ᵥ b = s + (1 - t) * b i := by
    calc
      o ⬝ᵥ b = ((fun _ : Fin m => (-1 : ℝ)) + Pi.single i (1 - t)) ⬝ᵥ b := by
                  simp [hodecomp]
      _ = (fun _ : Fin m => (-1 : ℝ)) ⬝ᵥ b + (Pi.single i (1 - t)) ⬝ᵥ b := by
            exact add_dotProduct (fun _ : Fin m => (-1 : ℝ)) (Pi.single i (1 - t)) b
      _ = s + (1 - t) * b i := by
            simp [s, single_dotProduct]
  have hlin : (1 - t) * b i = A := by
    calc
      (1 - t) * b i = (A / (b i)) * b i := by
        have ht_eq : t = 1 - A / (b i) := by rfl
        linarith [ht_eq]
      _ = A := by
            field_simp [hb_i_ne]
  have hA_gt : β - s < A := by
    have hle_abs : β - s + 1 ≤ |β - s + 1| := le_abs_self (β - s + 1)
    have hA_ge : β - s + 2 ≤ A := by
      dsimp [A]
      linarith
    linarith
  have hA_le : A ≤ β - s := by
    have : s + A ≤ β := by
      calc
        s + A = s + (1 - t) * b i := by rw [hlin]
        _ = o ⬝ᵥ b := by symm; exact ho_dot
        _ ≤ β := ho_le
    linarith
  linarith

/-- Once the separator normal is coordinatewise nonnegative and nonzero,
the separator level on the negative orthant is also nonnegative. -/
theorem nonneg_bound_of_le_on_openNegativeOrthant {m : ℕ}
    (b : Fin m → ℝ) (β : ℝ)
    (hO_upper : ∀ x : Fin m → ℝ, (∀ i, x i < 0) → x ⬝ᵥ b ≤ β)
    (hb_ne_zero : b ≠ 0)
    (hb_nonneg : ∀ i : Fin m, 0 ≤ b i) :
    0 ≤ β := by
  -- Contradict `β < 0` by testing a small negative constant vector in the orthant.
  by_contra hβ_nonneg
  have hβ_neg : β < 0 := lt_of_not_ge hβ_nonneg
  have hb_nontriv : ∃ i : Fin m, b i ≠ 0 := by
    by_contra hnone
    apply hb_ne_zero
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  rcases hb_nontriv with ⟨i0, hi0_ne⟩
  have hi0_pos : 0 < b i0 := lt_of_le_of_ne (hb_nonneg i0) (by simpa [eq_comm] using hi0_ne)
  have hsum_pos : 0 < Finset.sum Finset.univ b := by
    refine Finset.sum_pos' ?_ ?_
    · intro j hj
      exact hb_nonneg j
    · exact ⟨i0, by simp, hi0_pos⟩
  let t : ℝ := (-β) / (2 * (Finset.sum Finset.univ b))
  have hden_pos : 0 < 2 * (Finset.sum Finset.univ b) := by linarith
  have ht_pos : 0 < t := by
    have hnum_pos : 0 < -β := by linarith
    have : 0 < (-β) / (2 * (Finset.sum Finset.univ b)) := div_pos hnum_pos hden_pos
    simpa [t] using this
  let o : Fin m → ℝ := (-t) • (1 : Fin m → ℝ)
  have ho_mem : ∀ j, o j < 0 := by
    intro j
    have : o j = -t := by simp [o]
    rw [this]
    linarith
  have ho_le : o ⬝ᵥ b ≤ β := hO_upper o ho_mem
  have ho_dot : o ⬝ᵥ b = (-t) * (Finset.sum Finset.univ b) := by
    calc
      o ⬝ᵥ b = ((-t) • (1 : Fin m → ℝ)) ⬝ᵥ b := by simp [o]
      _ = (-t) • ((1 : Fin m → ℝ) ⬝ᵥ b) := by
            exact smul_dotProduct (-t) (1 : Fin m → ℝ) b
      _ = (-t) * ((1 : Fin m → ℝ) ⬝ᵥ b) := by simp
      _ = (-t) * (Finset.sum Finset.univ b) := by simp [one_dotProduct]
  have hhalf : (-t) * (Finset.sum Finset.univ b) = β / 2 := by
    have hsum_ne_zero : (Finset.sum Finset.univ b) ≠ 0 := by linarith
    calc
      (-t) * (Finset.sum Finset.univ b)
          = (-((-β) / (2 * (Finset.sum Finset.univ b)))) * (Finset.sum Finset.univ b) := by
                simp [t]
      _ = β / 2 := by
            field_simp [hsum_ne_zero]
  have : β / 2 ≤ β := by
    calc
      β / 2 = (-t) * (Finset.sum Finset.univ b) := by symm; exact hhalf
      _ = o ⬝ᵥ b := by symm; exact ho_dot
      _ ≤ β := ho_le
  linarith

/-- A nonempty convex coordinatewise upper set excluding the origin admits a nonzero
nonnegative normal whose dot product with every point of the set is nonnegative. -/
theorem exists_nonneg_support_of_upperSet_zero_not_mem
    {l : ℕ}
    (U : Set (Fin l → ℝ))
    (hUconv : Convex ℝ U)
    (hUupper : ∀ {u v : Fin l → ℝ}, u ∈ U → (∀ j : Fin l, u j ≤ v j) → v ∈ U)
    (hUne : U.Nonempty)
    (hzeroNotMemU : (fun _ : Fin l => (0 : ℝ)) ∉ U) :
    ∃ lamAffine : Fin l → ℝ,
      (∀ j : Fin l, 0 ≤ lamAffine j) ∧
        lamAffine ≠ 0 ∧
          (∀ u : Fin l → ℝ, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffine j * u j) := by
  -- Separate `U` from the negative orthant and orient the separator.
  let O : Set (Fin l → ℝ) := {o : Fin l → ℝ | ∀ j : Fin l, o j < 0}
  have hO_nonempty_convex : O.Nonempty ∧ Convex ℝ O := by
    simpa [O] using nonempty_convex_openNegativeOrthant (Fin l)
  have hUO_disjoint : Disjoint U O := by
    refine Set.disjoint_left.2 ?_
    intro u huU huO
    -- If `u ∈ U` lies in the negative orthant, upward-closedness forces `0 ∈ U`, contradiction.
    have huLeZero : ∀ j : Fin l, u j ≤ 0 := by
      intro j
      exact (huO j).le
    have hzeroMemU : (fun _ : Fin l => (0 : ℝ)) ∈ U := hUupper huU huLeZero
    exact hzeroNotMemU hzeroMemU
  have hUO_disjoint_intrinsic :
      Disjoint (intrinsicInterior ℝ U) (intrinsicInterior ℝ O) := by
    exact hUO_disjoint.mono intrinsicInterior_subset intrinsicInterior_subset
  have hsepExists : ∃ H : Set (Fin l → ℝ), HyperplaneSeparatesProperly l H U O := by
    exact (exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior
      (n := l) (C₁ := U) (C₂ := O)
      hUne hO_nonempty_convex.1 hUconv hO_nonempty_convex.2).2 hUO_disjoint_intrinsic
  rcases hsepExists with ⟨H, hHsep⟩
  rcases hyperplaneSeparatesProperly_oriented l H U O hHsep with
    ⟨b, β, hb_ne_zero, _hHdef, hU_lower, hO_upper, _hNotBothInH⟩
  -- Apply the open negative orthant bounds to the separator.
  have hb_nonneg : ∀ j : Fin l, 0 ≤ b j :=
    nonneg_coefficients_of_le_on_openNegativeOrthant b β hO_upper
  have hβ_nonneg : 0 ≤ β :=
    nonneg_bound_of_le_on_openNegativeOrthant b β hO_upper hb_ne_zero
      hb_nonneg
  refine ⟨b, hb_nonneg, hb_ne_zero, ?_⟩
  intro u huU
  have hβ_le : β ≤ u ⬝ᵥ b := hU_lower u huU
  have hdot_nonneg : 0 ≤ u ⬝ᵥ b := le_trans hβ_nonneg hβ_le
  simpa [dotProduct, mul_comm, mul_left_comm, mul_assoc] using hdot_nonneg
