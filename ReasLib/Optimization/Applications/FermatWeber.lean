/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Field.Basic
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialAffineNorm
public import ReasLib.Analysis.Convex.Subdifferential.Composition
public import ReasLib.Analysis.Convex.SubdifferentialSum
public import ReasLib.Analysis.Convex.Subdifferential.Optimality

/-!
# The Fermat–Weber problem

The objective is a finite weighted sum of distances to given sites. In
Euclidean space with nonnegative weights, its subdifferential is the
Minkowski sum of weighted balls at coincident sites and singleton
normalized displacements at the other sites. A minimizer away from the
sites has zero total displacement, and for distinct sites a site minimizes
exactly when its residual balance has norm at most its weight.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

open scoped BigOperators Pointwise
open InnerProductSpace
open Metric

@[expose] public section

variable {m : ℕ} {α : Type*}
variable [PseudoMetricSpace α]

/-- The Fermat-Weber objective is the weighted finite sum of distances to indexed sites. -/
public def fermatWeberObjective
    (ω : Fin m → ℝ) (a : Fin m → α) :
    α → ℝ :=
  fun x ↦ ∑ i, ω i * dist x (a i)

/-- Evaluating the Fermat-Weber objective at `x` gives the weighted sum of the distances from `x`
to the sites `a i`. -/
@[simp] public theorem fermatWeberObjective_apply
    (ω : Fin m → ℝ) (a : Fin m → α) (x : α) :
    fermatWeberObjective ω a x = ∑ i, ω i * dist x (a i) :=
  rfl

section SeminormedAddCommGroup

variable {E : Type*} [SeminormedAddCommGroup E]

/-- In a seminormed additive commutative group, the Fermat-Weber objective is the weighted sum
of the norms of the differences from the sites. -/
@[simp] public theorem fermatWeberObjective_apply_eq_sum_norm
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) :
    fermatWeberObjective ω a x = ∑ i, ω i * ‖x - a i‖ := by
  simp [fermatWeberObjective, dist_eq_norm]

end SeminormedAddCommGroup

section Real

/-- On the real line with unit weights, the Fermat-Weber objective is the sum of absolute
deviations from the sites. -/
@[simp] public theorem fermatWeberObjective_one_apply_eq_sum_abs
    (a : Fin m → ℝ) (x : ℝ) :
    fermatWeberObjective (fun _ : Fin m ↦ (1 : ℝ)) a x = ∑ i, |x - a i| := by
  simpa using
    (fermatWeberObjective_apply_eq_sum_norm (fun _ : Fin m ↦ (1 : ℝ)) a x)

end Real


section
variable {m d : ℕ}
-- Local declaration justification (source-local notation): preserve the concise dimension-dependent Euclidean-space binders from the source API.
local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma euclideanSubdifferentialAt_const_mul_eq_smul
    {f : E → ℝ} {x : E}
    (a : ℝ) (ha : 0 ≤ a) (hf : ConvexOn ℝ Set.univ f) :
    euclideanSubdifferentialAt (fun y ↦ a * f y) x = a • euclideanSubdifferentialAt f x := by
  ext z
  rw [mem_euclideanSubdifferentialAt_iff,
    subdifferentialAt_const_mul_eq_smul_subdifferentialAt a ha hf,
    Set.mem_smul_set, Set.mem_smul_set]
  constructor
  · rintro ⟨φ, hφ, hEq⟩
    -- Pull the owner-side witness back through the Riesz identification.
    rcases (toDual ℝ E).surjective φ with ⟨w, rfl⟩
    refine ⟨w, ?_, ?_⟩
    · simpa [mem_euclideanSubdifferentialAt_iff,
        InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hφ
    · apply (toDualMap ℝ E).injective
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hEq
  · rintro ⟨w, hw, rfl⟩
    -- Push the Euclidean witness forward to the owner-side subdifferential.
    refine ⟨toDualMap ℝ E w, ?_, ?_⟩
    · simpa [mem_euclideanSubdifferentialAt_iff] using hw
    · simp

/-- A linear equivalence maps a finite Minkowski sum of sets to the finite sum of their images. -/
private theorem linearEquiv_image_finset_sum
    {κ : Type*}
    (e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) (s : Finset κ)
    (g : κ → Set (Module.Dual ℝ E)) :
    e '' s.sum g = s.sum (fun i ↦ e '' g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · ext ψ
    simp
  · intro i s hi hs
    simp [Finset.sum_insert, hi, hs, Set.image_add]

/-- The Euclidean subdifferential of a finite sum of convex functions is the Minkowski sum of the individual Euclidean subdifferentials. -/
private lemma euclideanSubdifferentialAt_finset_sum_eq_sum
    (f : Fin m → E → ℝ) (x : E)
    (hconvex : ∀ i : Fin m, ConvexOn ℝ Set.univ (f i)) :
    euclideanSubdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x =
      ∑ i : Fin m, euclideanSubdifferentialAt (f i) x := by
  classical
  let F : Fin m → E → EReal := fun i y ↦ (f i y : EReal)
  have h_ne_bot : ∀ i : Fin m, ∀ y : E, F i y ≠ ⊥ := by
    intro i y
    simp [F]
  have hconvexF : ∀ i : Fin m, is_convex_function (F i) := by
    intro i
    refine (is_convex_function_iff_convexOn_toReal ?_).2 ?_
    · intro y hy
      simp [F]
    · simpa [F, effective_domain] using hconvex i
  have hqual : (⋂ i : Fin m, intrinsicInterior ℝ (effective_domain (F i))).Nonempty := by
    refine ⟨x, ?_⟩
    simp [F, effective_domain]
  have hsum :
      (fun y ↦ ((∑ i : Fin m, f i y : ℝ) : EReal)) = fun y ↦ ∑ i : Fin m, F i y := by
    funext y
    change Real.toEReal (∑ i : Fin m, f i y) =
      ∑ i : Fin m, Real.toEReal (f i y)
    exact
      map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal)
        (fun i : Fin m ↦ f i y) Finset.univ
  let e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  have howner :
      subdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x =
        ∑ i : Fin m, subdifferentialAt (f i) x := by
    have hsub :
        subdifferential (fun y ↦ ∑ i : Fin m, F i y) x =
          ∑ i : Fin m, subdifferential (F i) x :=
      Subdifferential.finset_sum_eq_of_intrinsicInterior F x Finset.univ
        (by intro i hi y; exact h_ne_bot i y)
        (by intro i hi; exact hconvexF i)
        (by simpa using hqual)
    have himage :
        e '' subdifferential (fun y ↦ ∑ i : Fin m, F i y) x =
          ∑ i : Fin m, e '' subdifferential (F i) x := by
      rw [hsub]
      simpa [e] using
        linearEquiv_image_finset_sum e Finset.univ (fun i ↦ subdifferential (F i) x)
    have hstrong : ∀ i : Fin m, e '' subdifferential (F i) x = subdifferentialAt (f i) x := by
      intro i
      simpa [subdifferentialAt, F, e] using
        (strongDualSubdifferential_eq_image_subdifferential (F i) x).symm
    calc
      subdifferentialAt (fun y ↦ ∑ i : Fin m, f i y) x
          = strongDualSubdifferential (fun y ↦ ∑ i : Fin m, F i y) x := by
              rw [subdifferentialAt, hsum]
      _ = e '' subdifferential (fun y ↦ ∑ i : Fin m, F i y) x := by
            simpa [e] using
              (strongDualSubdifferential_eq_image_subdifferential
                (fun y ↦ ∑ i : Fin m, F i y) x)
      _ = ∑ i : Fin m, e '' subdifferential (F i) x := himage
      _ = ∑ i : Fin m, subdifferentialAt (f i) x := by
            simp [hstrong]
  ext z
  rw [mem_euclideanSubdifferentialAt_iff, howner, Set.mem_fintype_sum, Set.mem_fintype_sum]
  constructor
  · rintro ⟨φ, hφ, hsum⟩
    -- Choose Euclidean witnesses for each owner-side summand.
    choose w hw using fun i : Fin m ↦ (toDual ℝ E).surjective (φ i)
    have hwi : ∀ i : Fin m, toDualMap ℝ E (w i) = φ i := by
      intro i
      ext y
      have hEval := congrArg (fun ψ : StrongDual ℝ E ↦ ψ y) (hw i)
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hEval
    refine ⟨w, ?_, ?_⟩
    · intro i
      simpa [mem_euclideanSubdifferentialAt_iff, hwi i] using hφ i
    · apply (toDualMap ℝ E).injective
      calc
        toDualMap ℝ E (∑ i : Fin m, w i) = ∑ i : Fin m, toDualMap ℝ E (w i) := by
          simp
        _ = ∑ i : Fin m, φ i := by
          simp [hwi]
        _ = toDualMap ℝ E z := hsum
  · rintro ⟨w, hw, rfl⟩
    -- Push the Euclidean summand witnesses forward and use linearity of the Riesz map.
    refine ⟨fun i : Fin m ↦ toDualMap ℝ E (w i), ?_, ?_⟩
    · intro i
      simpa [mem_euclideanSubdifferentialAt_iff] using hw i
    · exact
        (map_sum (toDualMap ℝ E) (fun i : Fin m ↦ w i) Finset.univ).symm

/-- The finite Minkowski sum of singleton sets is the singleton containing the sum of their points. -/
private lemma finset_sum_singleton_eq_singleton_sum
    {ι : Type*} (s : Finset ι) (v : ι → E) :
    Finset.sum s (fun i ↦ ({v i} : Set E)) = ({Finset.sum s v} : Set E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Set.singleton_zero]
  | @insert i s hi hs =>
      -- Peel off one singleton term and fold the remaining singleton sum into one point.
      simp [Finset.sum_insert, hi, hs]

/-- A Minkowski sum with one closed ball and singleton summands is the translate of that ball by the sum of the singleton points. -/
private lemma finsetSumAtSite_eq_translateClosedBall
    (v : Fin m → E) (r : ℝ) (j : Fin m) :
    (∑ i : Fin m, if i = j then closedBall (0 : E) r else ({v i} : Set E)) =
      (fun w : E ↦ (Finset.univ.erase j).sum v + w) '' closedBall (0 : E) r := by
  classical
  calc
    (∑ i : Fin m, if i = j then closedBall (0 : E) r else ({v i} : Set E))
        = Finset.sum (Finset.univ.erase j) (fun i ↦ ({v i} : Set E)) + closedBall (0 : E) r := by
          -- Split off the unique ball term at index `j`.
          calc
            (∑ i : Fin m, if i = j then closedBall (0 : E) r else ({v i} : Set E))
                = Finset.sum (Finset.univ.erase j) (fun i ↦
                    if i = j then closedBall (0 : E) r else ({v i} : Set E)) +
                    (if j = j then closedBall (0 : E) r else ({v j} : Set E)) := by
                      simpa using
                        (Finset.sum_erase_add
                          Finset.univ
                          (fun i : Fin m ↦
                            if i = j then closedBall (0 : E) r else ({v i} : Set E))
                          (Finset.mem_univ j)).symm
            _ = Finset.sum (Finset.univ.erase j) (fun i ↦ ({v i} : Set E)) +
                  closedBall (0 : E) r := by
                  congr 1
                  · refine Finset.sum_congr rfl ?_
                    intro i hi
                    simp [(Finset.mem_erase.mp hi).1]
                  · simp
    _ = {(Finset.univ.erase j).sum v} + closedBall (0 : E) r := by
          rw [finset_sum_singleton_eq_singleton_sum]
    _ = (fun w : E ↦ (Finset.univ.erase j).sum v + w) '' closedBall (0 : E) r := by
          simp

/-- For a nonnegative weight, the Euclidean subdifferential of a weighted distance is a closed ball at the site and a singleton normalized direction away from it. -/
theorem weightedDist_subdifferentialAt_eq_piecewise
    (ω : ℝ) (hω : 0 ≤ ω) (a x : E) :
    euclideanSubdifferentialAt (fun y : E ↦ ω * dist y a) x =
      if x = a then
        closedBall (0 : E) ω
      else
        {ω • ((‖x - a‖)⁻¹ • (x - a))} := by
  have hdist :
      euclideanSubdifferentialAt (fun y : E ↦ dist y a) x =
        if x = a then
          closedBall (0 : E) 1
        else
          {(‖x - a‖)⁻¹ • (x - a)} := by
    -- Specialize the affine `ℓ₂` formula to the identity map translated by `-a`, then split
    -- into the zero and nonzero branches explicitly.
    by_cases hxa : x = a
    · subst hxa
      simpa [dist_eq_norm, sub_eq_add_neg] using
        (euclidean_subdifferentialAt_affine_l2_norm_eq_image_closedBall_of_eq_zero
          (1 : Matrix (Fin d) (Fin d) ℝ) (-x) x (by simp))
    · have hne :
          (Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) x + -a ≠ 0 := by
        intro hz
        apply hxa
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hz)
      simpa [hxa, dist_eq_norm, sub_eq_add_neg, smul_add] using
        (euclidean_subdifferentialAt_affine_l2_norm_eq_singleton_of_ne_zero
          (1 : Matrix (Fin d) (Fin d) ℝ) (-a) x hne)
  have hconvex : ConvexOn ℝ Set.univ (fun y : E ↦ dist y a) := convexOn_univ_dist a
  calc
    euclideanSubdifferentialAt (fun y : E ↦ ω * dist y a) x
        = ω • euclideanSubdifferentialAt (fun y : E ↦ dist y a) x := by
            rw [euclideanSubdifferentialAt_const_mul_eq_smul ω hω hconvex]
    _ = ω •
          (if x = a then
            closedBall (0 : E) 1
          else
            {(‖x - a‖)⁻¹ • (x - a)}) := by
            rw [hdist]
    _ = if x = a then
          closedBall (0 : E) ω
        else
          {ω • ((‖x - a‖)⁻¹ • (x - a))} := by
            -- Scale the two branches separately: the unit ball becomes radius `ω`, and the
            -- singleton branch scales pointwise.
            by_cases hxa : x = a
            · simp only [hxa, ite_eq_left]
              rw [_root_.smul_closedBall ω (0 : E) zero_le_one, smul_zero,
                Real.norm_of_nonneg hω, mul_one]
            · simp only [hxa, ite_false, Set.smul_set_singleton, smul_smul]

/-- For nonnegative weights, the Euclidean subdifferential of the Fermat-Weber objective is the finite Minkowski sum of the single-site subdifferentials, with a closed ball at each coincident site and a normalized singleton elsewhere. -/
theorem fermatWeberObjective_subdifferentialAt_eq_finset_sum_piecewise
    (ω : Fin m → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : Fin m → E) (x : E) :
    euclideanSubdifferentialAt (fermatWeberObjective ω a) x =
      ∑ i : Fin m,
        if x = a i then
          closedBall (0 : E) (ω i)
        else
          {ω i • ((‖x - a i‖)⁻¹ • (x - a i))} := by
  have hconvex : ∀ i : Fin m, ConvexOn ℝ Set.univ (fun y : E ↦ ω i * dist y (a i)) := by
    intro i
    exact (convexOn_univ_dist (a i)).smul (hω i)
  calc
    euclideanSubdifferentialAt (fermatWeberObjective ω a) x
        = euclideanSubdifferentialAt (fun y : E ↦ ∑ i : Fin m, ω i * dist y (a i)) x := by
            rfl
    _ = ∑ i : Fin m, euclideanSubdifferentialAt (fun y : E ↦ ω i * dist y (a i)) x := by
          rw [euclideanSubdifferentialAt_finset_sum_eq_sum
            (fun i : Fin m ↦ fun y : E ↦ ω i * dist y (a i)) x hconvex]
    _ = ∑ i : Fin m,
          if x = a i then
            closedBall (0 : E) (ω i)
          else
            {ω i • ((‖x - a i‖)⁻¹ • (x - a i))} := by
          -- Rewrite each one-site summand with the already established piecewise formula.
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa using weightedDist_subdifferentialAt_eq_piecewise
            (ω i) (hω i) (a i) x

/-- If the evaluation point is outside the range of the sites, the Euclidean subdifferential of the Fermat-Weber objective is the singleton containing the weighted sum of normalized displacements. -/
theorem fermatWeberObjective_subdifferentialAt_eq_singleton_of_not_mem_range
    (ω : Fin m → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : Fin m → E)
    (x : E) (hx : x ∉ Set.range a) :
    euclideanSubdifferentialAt (fermatWeberObjective ω a) x =
      {∑ i : Fin m, ω i • ((‖x - a i‖)⁻¹ • (x - a i))} := by
  have hxa : ∀ i : Fin m, x ≠ a i := by
    intro i hxi
    exact hx ⟨i, hxi.symm⟩
  calc
    euclideanSubdifferentialAt (fermatWeberObjective ω a) x
        = ∑ i : Fin m, ({ω i • ((‖x - a i‖)⁻¹ • (x - a i))} : Set E) := by
            rw [fermatWeberObjective_subdifferentialAt_eq_finset_sum_piecewise
              ω hω a x]
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [hxa i]
    _ = {∑ i : Fin m, ω i • ((‖x - a i‖)⁻¹ • (x - a i))} := by
          -- Once every summand is a singleton, the whole Minkowski sum is a singleton.
          rw [finset_sum_singleton_eq_singleton_sum]

/-- For injective sites, the Euclidean subdifferential at a site is the translate of its weighted closed ball by the weighted sum over all other sites. -/
theorem fermatWeberObjective_subdifferentialAt_eq_image_closedBall_at_site
    (ω : Fin m → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : Fin m → E) (ha : Function.Injective a)
    (j : Fin m) :
    euclideanSubdifferentialAt (fermatWeberObjective ω a) (a j) =
      (fun v : E ↦
        (Finset.univ.erase j).sum
            (fun i : Fin m ↦ ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))) + v) ''
        closedBall (0 : E) (ω j) := by
  have hsplit :
      (∑ i : Fin m,
        if a j = a i then
          closedBall (0 : E) (ω i)
        else
          ({ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))} : Set E)) =
        ∑ i : Fin m,
          if i = j then
            closedBall (0 : E) (ω j)
          else
            ({ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))} : Set E) := by
    -- Injectivity converts the site test `a j = a i` into the index test `i = j`.
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hij : i = j
    · subst hij
      simp
    · have haji : a j ≠ a i := by
        intro hEq
        apply hij
        exact (ha hEq).symm
      simp [hij, haji]
  calc
    euclideanSubdifferentialAt (fermatWeberObjective ω a) (a j)
        = ∑ i : Fin m,
            if a j = a i then
              closedBall (0 : E) (ω i)
            else
              ({ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))} : Set E) := by
                simpa using
                  (fermatWeberObjective_subdifferentialAt_eq_finset_sum_piecewise
                    ω hω a (a j))
    _ = ∑ i : Fin m,
          if i = j then
            closedBall (0 : E) (ω j)
          else
            ({ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))} : Set E) := hsplit
    _ = (fun v : E ↦
          (Finset.univ.erase j).sum
              (fun i : Fin m ↦ ω i • ((‖a j - a i‖)⁻¹ • (a j - a i))) + v) ''
          closedBall (0 : E) (ω j) := by
            -- Isolate the unique ball term and package the residual singleton sum as a
            -- translation.
            simpa using
              (finsetSumAtSite_eq_translateClosedBall
                (fun i : Fin m ↦ ω i • ((‖a j - a i‖)⁻¹ • (a j - a i)))
                (ω j) j)

end

noncomputable section BalanceCriteria

variable {m d : ℕ}
-- Local declaration justification (source-local notation): preserve concise dimension-dependent Euclidean-space binders in this migrated API.
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The weighted normalized displacement vector from site `a i` to `x`. -/
public def fermatWeberBalanceTerm (ω : Fin m → ℝ) (a : Fin m → E) (x : E) (i : Fin m) : E :=
  ω i • ((‖x - a i‖)⁻¹ • (x - a i))

/-- The residual balance vector at site `a j`, summing over all other indexed sites. -/
public def fermatWeberResidualBalance (ω : Fin m → ℝ) (a : Fin m → E) (j : Fin m) : E :=
  (Finset.univ.erase j).sum (fermatWeberBalanceTerm ω a (a j))

/-- The balance term unfolds to the weighted normalized displacement. -/
@[simp] public theorem fermatWeberBalanceTerm_apply
    (ω : Fin m → ℝ) (a : Fin m → E) (x : E) (i : Fin m) :
    fermatWeberBalanceTerm ω a x i = ω i • ((‖x - a i‖)⁻¹ • (x - a i)) := rfl

/-- The residual balance unfolds to the sum over the erased index. -/
@[simp] public theorem fermatWeberResidualBalance_eq_sum_erase
    (ω : Fin m → ℝ) (a : Fin m → E) (j : Fin m) :
    fermatWeberResidualBalance ω a j =
      (Finset.univ.erase j).sum (fermatWeberBalanceTerm ω a (a j)) := rfl

private lemma zero_mem_translateClosedBall_iff_norm_le
    (s : E) (r : ℝ) :
    (0 : E) ∈ (fun v : E ↦ s + v) '' Metric.closedBall (0 : E) r ↔ ‖s‖ ≤ r := by
  constructor
  · rintro ⟨v, hv, hv0⟩
    have hv_eq : v = -s := by
      rw [eq_neg_iff_add_eq_zero]
      simpa [add_comm] using hv0
    have hv_norm : ‖v‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    simpa [hv_eq, norm_neg] using hv_norm
  · intro hs
    refine ⟨-s, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm, norm_neg] using hs
    · simp

/-- Off-site global minimizers are exactly the points where the weighted balance vanishes. -/
public theorem isMinOn_fermatWeberObjective_iff_balance_of_not_mem_range
    (ω : Fin m → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : Fin m → E)
    (x : E) (hx : x ∉ Set.range a) :
    IsMinOn (fermatWeberObjective ω a) Set.univ x ↔
      ∑ i, fermatWeberBalanceTerm ω a x i = 0 := by
  rw [isMinOn_univ_iff_zero_mem_subdifferentialAt]
  have hzero :
      ((0 : StrongDual ℝ E) ∈ subdifferentialAt (fermatWeberObjective ω a) x) ↔
        (0 : E) ∈ euclideanSubdifferentialAt (fermatWeberObjective ω a) x := by
    rw [← (InnerProductSpace.toDualMap ℝ E).map_zero]
    exact (mem_euclideanSubdifferentialAt_iff).symm
  rw [hzero,
    fermatWeberObjective_subdifferentialAt_eq_singleton_of_not_mem_range ω hω a x hx]
  simp [Set.mem_singleton_iff, fermatWeberBalanceTerm, eq_comm]

/-- At an injective site, global minimality is equivalent to the residual norm bound. -/
public theorem isMinOn_fermatWeberObjective_iff_residualBound_at_site
    (ω : Fin m → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : Fin m → E) (ha : Function.Injective a)
    (j : Fin m) :
    IsMinOn (fermatWeberObjective ω a) Set.univ (a j) ↔
      ‖fermatWeberResidualBalance ω a j‖ ≤ ω j := by
  rw [isMinOn_univ_iff_zero_mem_subdifferentialAt]
  have hzero :
      ((0 : StrongDual ℝ E) ∈ subdifferentialAt (fermatWeberObjective ω a) (a j)) ↔
        (0 : E) ∈ euclideanSubdifferentialAt (fermatWeberObjective ω a) (a j) := by
    rw [← (InnerProductSpace.toDualMap ℝ E).map_zero]
    exact (mem_euclideanSubdifferentialAt_iff).symm
  rw [hzero,
    fermatWeberObjective_subdifferentialAt_eq_image_closedBall_at_site ω hω a ha j]
  rw [zero_mem_translateClosedBall_iff_norm_le]
  simp [fermatWeberResidualBalance, fermatWeberBalanceTerm]

/-- A global minimizer either is off-site and balanced, or is a site satisfying its residual bound. -/
public theorem isMinOn_fermatWeberObjective_iff_balance_or_site_bound
    (ω : Fin m → ℝ) (a : Fin m → E) (ha : Function.Injective a)
    (hω : ∀ i, 0 ≤ ω i) (x : E) :
    IsMinOn (fermatWeberObjective ω a) Set.univ x ↔
      (x ∉ Set.range a ∧ ∑ i, fermatWeberBalanceTerm ω a x i = 0) ∨
        ∃ j : Fin m, x = a j ∧ ‖fermatWeberResidualBalance ω a j‖ ≤ ω j := by
  classical
  by_cases hx : x ∈ Set.range a
  · rcases hx with ⟨j, rfl⟩
    rw [isMinOn_fermatWeberObjective_iff_residualBound_at_site ω hω a ha j]
    constructor
    · intro hmin
      exact Or.inr ⟨j, rfl, hmin⟩
    · rintro (hOff | hOn)
      · exact False.elim (hOff.1 ⟨j, rfl⟩)
      · rcases hOn with ⟨k, hkx, hkbound⟩
        have hk : k = j := by
          apply ha
          simpa using hkx.symm
        subst hk
        simpa using hkbound
  · rw [isMinOn_fermatWeberObjective_iff_balance_of_not_mem_range ω hω a x hx]
    constructor
    · intro hbalance
      exact Or.inl ⟨hx, hbalance⟩
    · rintro (hOff | hOn)
      · exact hOff.2
      · rcases hOn with ⟨j, hxj, _⟩
        exact False.elim (hx ⟨j, hxj.symm⟩)

end BalanceCriteria
