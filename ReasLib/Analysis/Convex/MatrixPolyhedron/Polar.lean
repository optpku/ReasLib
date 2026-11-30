module

public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Analysis.Convex.PolarSet.Lineality
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone
public import ReasLib.Optimization.LinearProgramming
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open WithLp
open scoped BigOperators Matrix Pointwise Set

namespace Matrix

/-- Membership in the polar of the Euclidean image of a polyhedron is
exactly validity of the corresponding dot-product inequality on the raw polyhedron. -/
private lemma mem_polar_image_polyhedron_iff_valid_inequality
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ ((toLp 2) '' primal_feasible_region a b)ᵒ⊙ ↔
      is_valid_inequality (primal_feasible_region a b) (WithLp.ofLp y) 1 := by
  rw [Set.mem_polarSet_iff_dotProduct, is_valid_inequality_iff]
  constructor
  · intro hy x hx
    exact hy (toLp 2 x) ⟨x, hx, rfl⟩
  · rintro hy _ ⟨x, hx, rfl⟩
    exact hy hx

/-- The mixed right-hand-side dot product is the sum of the early
coefficients. -/
private lemma dotProduct_mixed_rhs_eq_sum_early
    {m : ℕ} (k : ℕ) (u : Fin m → ℝ) :
    u ⬝ᵥ (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0) =
      ∑ i : {j : Fin m // j.1 < k}, u i.1 := by
  let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < k)
  let e : {x // x ∈ s} ≃ {j : Fin m // j.1 < k} :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ s := x.2
        simpa [s] using (Finset.mem_filter.mp hx).2⟩
      invFun := fun x ↦ ⟨x.1, by simp [s, x.2]⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro x
        ext
        rfl }
  -- Rewrite the mixed right-hand side to the filtered early-index sum.
  calc
    u ⬝ᵥ (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0)
        = ∑ i : Fin m, if i.1 < k then u i else 0 := by
            simp [dotProduct]
    _ = Finset.sum s u := by
          simp [s, Finset.sum_filter]
    _ = ∑ i : {x // x ∈ s}, u i.1 := by
          rw [← Finset.sum_attach, Finset.attach_eq_univ]
    _ = ∑ i : {j : Fin m // j.1 < k}, u i.1 := by
          exact Fintype.sum_equiv e _ _ (fun i ↦ rfl)

/-- Splitting a row combination into the early and late rows gives a
pointwise sum decomposition of the resulting vector. -/
private lemma vecMul_split_lt_ge
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (u : Fin m → ℝ) :
    u ᵥ* a =
      (fun j : Fin n ↦ ∑ i : {r : Fin m // r.1 < k}, ((u i.1) * (a i.1 j))) +
        (fun j : Fin n ↦ ∑ i : {r : Fin m // k ≤ r.1}, ((u i.1) * (a i.1 j))) := by
  let sLt : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ r.1 < k)
  let sGe : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ ¬ r.1 < k)
  let eLt : {x // x ∈ sLt} ≃ {r : Fin m // r.1 < k} :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ sLt := x.2
        simpa [sLt] using (Finset.mem_filter.mp hx).2⟩
      invFun := fun x ↦ ⟨x.1, by simp [sLt, x.2]⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro x
        ext
        rfl }
  let eGe : {x // x ∈ sGe} ≃ {r : Fin m // k ≤ r.1} :=
    { toFun := fun x ↦ ⟨x.1, by
        have hx : x.1 ∈ sGe := x.2
        have hx' : ¬ x.1.1 < k := by
          simpa [sGe] using (Finset.mem_filter.mp hx).2
        exact Nat.le_of_not_gt hx'⟩
      invFun := fun x ↦ ⟨x.1, by
        simp [sGe, x.2]⟩
      left_inv := by
        intro x
        ext
        rfl
      right_inv := by
        intro x
        ext
        rfl }
  funext j
  let f : Fin m → ℝ := fun i ↦ (u i) * (a i j)
  have hLt :
      Finset.sum sLt f = ∑ i : {r : Fin m // r.1 < k}, f i.1 := by
    calc
      Finset.sum sLt f = ∑ i : {x // x ∈ sLt}, f i.1 := by
        rw [← Finset.sum_attach, Finset.attach_eq_univ]
      _ = ∑ i : {r : Fin m // r.1 < k}, f i.1 := by
        exact Fintype.sum_equiv eLt _ _ (fun i ↦ rfl)
  have hGe :
      Finset.sum sGe f = ∑ i : {r : Fin m // k ≤ r.1}, f i.1 := by
    calc
      Finset.sum sGe f = ∑ i : {x // x ∈ sGe}, f i.1 := by
        rw [← Finset.sum_attach, Finset.attach_eq_univ]
      _ = ∑ i : {r : Fin m // k ≤ r.1}, f i.1 := by
        exact Fintype.sum_equiv eGe _ _ (fun i ↦ rfl)
  -- Split the full row sum into the early and late filters, then transport each filter to the
  -- corresponding subtype-indexed family.
  calc
    (u ᵥ* a) j = ∑ i : Fin m, f i := by
      simp [Matrix.vecMul, dotProduct, f]
    _ = Finset.sum sLt f + Finset.sum sGe f := by
          simpa [sLt, sGe, f] using
            (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun r : Fin m ↦ r.1 < k) f).symm
    _ = ∑ i : {r : Fin m // r.1 < k}, f i.1 +
          ∑ i : {r : Fin m // k ≤ r.1}, f i.1 := by
            rw [hLt, hGe]
    _ =
        (fun j : Fin n ↦ ∑ i : {r : Fin m // r.1 < k}, (u i.1) * (a i.1 j)) j +
          (fun j : Fin n ↦ ∑ i : {r : Fin m // k ≤ r.1}, (u i.1) * (a i.1 j)) j := by
            rfl

/-- A nonnegative combination of the early rows with total weight at most
`1` lies in the convex hull of `0` and those rows. -/
private lemma early_row_combination_mem_convexHull
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (u : {j : Fin m // j.1 < k} → ℝ)
    (hu_nonneg : ∀ i, 0 ≤ u i)
    (hu_sum_le : ∑ i, u i ≤ 1) :
    toLp 2 (fun j : Fin n ↦ ∑ i : {l : Fin m // l.1 < k}, ((u i) * (a i.1 j))) ∈
      convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) := by
  let w : Option {j : Fin m // j.1 < k} → ℝ
    | none => 1 - ∑ i, u i
    | some i => u i
  let z : Option {j : Fin m // j.1 < k} → EuclideanSpace ℝ (Fin n)
    | none => 0
    | some i => toLp 2 (a i.1)
  -- Add the missing slack as the weight of the origin and package the resulting family as a
  -- finite convex combination.
  refine mem_convexHull_of_exists_fintype w z ?_ ?_ ?_ ?_
  · intro o
    cases o with
    | none =>
        exact sub_nonneg.mpr hu_sum_le
    | some i =>
        exact hu_nonneg i
  · calc
      ∑ o, w o = w none + ∑ i, w (some i) := by
        rw [Fintype.sum_option]
      _ = (1 - ∑ i, u i) + ∑ i, u i := by
        simp [w]
      _ = 1 := by
        ring
  · intro o
    cases o with
    | none =>
        simp [z]
    | some i =>
        exact Or.inr (Set.mem_range_self i)
  · ext j
    -- Evaluating the convex combination coordinatewise recovers exactly the prescribed early-row
    -- linear combination.
    calc
      (∑ o, w o • z o) j = (w none • z none + ∑ i, w (some i) • z (some i)) j := by
        rw [Fintype.sum_option]
      _ = (∑ i : {l : Fin m // l.1 < k}, u i • toLp 2 (a i.1)) j := by
        simp [w, z]
      _ = ∑ i : {l : Fin m // l.1 < k}, (u i) * (a i.1 j) := by
        simp [smul_eq_mul]

/-- A conic combination of vectors that all pair nonpositively with `x`
still pairs nonpositively with `x`. -/
private lemma dotProduct_nonpos_of_isConicCombination
    {n q : ℕ} {x y : Fin n → ℝ} {r : Fin q → Fin n → ℝ}
    (hcomb : Conic.IsConicCombination ℝ y r)
    (hr_nonpos : ∀ j, r j ⬝ᵥ x ≤ 0) :
    y ⬝ᵥ x ≤ 0 := by
  rcases hcomb with ⟨coeff, hcoeff_nonneg, hsum⟩
  -- Expand the conic combination and estimate each summand coefficientwise.
  calc
    y ⬝ᵥ x = (∑ j, coeff j • r j) ⬝ᵥ x := by
      simp [hsum]
    _ = ∑ j, (coeff j • r j) ⬝ᵥ x := by
          simpa using
            (sum_dotProduct Finset.univ (fun j : Fin q ↦ coeff j • r j) x)
    _ = ∑ j : Fin q, (coeff j) * (r j ⬝ᵥ x) := by
          simp [smul_eq_mul]
    _ ≤ 0 := by
          refine Finset.sum_nonpos ?_
          intro j hj
          exact mul_nonpos_of_nonneg_of_nonpos (hcoeff_nonneg j) (hr_nonpos j)

/-- A nonnegative combination of the late rows lies in the cone image of
those rows. -/
private lemma late_row_combination_mem_cone_image
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (u : {j : Fin m // k ≤ j.1} → ℝ)
    (hu_nonneg : ∀ i, 0 ≤ u i) :
    toLp 2 (fun j : Fin n ↦ ∑ i : {l : Fin m // k ≤ l.1}, ((u i) * (a i.1 j))) ∈
      (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))) := by
  let r : Fin n → ℝ := fun j : Fin n ↦ ∑ i : {l : Fin m // k ≤ l.1}, ((u i) * (a i.1 j))
  have hr : r ∈ Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1)) := by
    -- Use the normalized finite-family cone adapter on the late-row subtype family.
    simpa [r] using
      Conic.finite_weighted_sum_mem_cone_range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1) u hu_nonneg
  exact ⟨r, hr, rfl⟩

/-- Every cone combination of the late rows has nonpositive pairing with
every point of the mixed-right-hand-side polyhedron. -/
private lemma late_cone_dotProduct_nonpos
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    {x r : Fin n → ℝ}
    (hx : x ∈ primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0))
    (hr : r ∈ Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))) :
    r ⬝ᵥ x ≤ 0 := by
  rcases (Conic.mem_cone_iff (R := ℝ)).1 hr with ⟨q, s, hs_source, hs_comb⟩
  -- Every late generator already satisfies the homogeneous inequality, so the whole cone
  -- combination does as well.
  refine dotProduct_nonpos_of_isConicCombination hs_comb ?_
  intro j
  rcases hs_source j with ⟨i, hi_eq⟩
  have hrow : (a *ᵥ x) i.1 ≤ if i.1.1 < k then (1 : ℝ) else 0 := hx i.1
  have hlate : ¬ i.1.1 < k := Nat.not_lt.mpr i.2
  have hsj : s j = a i.1 := by
    simpa using hi_eq.symm
  rw [hsj]
  simpa [Matrix.mulVec, hlate] using hrow

/-- The mixed-hull side always pairs with a point of the mixed-right-hand
side polyhedron by at most `1`. -/
private lemma mixed_hull_pairing_le_one_of_mem_mixed_rhs_polyhedron
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    {x : Fin n → ℝ}
    {y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0))
    (hy :
      y ∈ convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) +
        (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1)))) :
    inner ℝ y (toLp 2 x) ≤ 1 := by
  let H : Set (EuclideanSpace ℝ (Fin n)) := {z | inner ℝ z (toLp 2 x) ≤ 1}
  rcases Set.mem_add.mp hy with ⟨y₀, hy₀, r, hr, rfl⟩
  have hsource_subset :
      ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) ⊆ H := by
    intro z hz
    rcases hz with rfl | hz
    · simp [H]
    · rcases hz with ⟨i, rfl⟩
      have hrow : (a *ᵥ x) i.1 ≤ if i.1.1 < k then (1 : ℝ) else 0 := hx i.1
      -- The early generators satisfy the inhomogeneous bound `≤ 1` from the polyhedron
      -- definition.
      simpa [H, primal_feasible_region, Matrix.mulVec, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
        i.2] using hrow
  have hH_convex : Convex ℝ H := by
    -- Identify the controlling halfspace with the polar of the singleton `{toLp 2 x}`.
    simpa [H, Set.polarSet_eq_setOf_forall_inner_left_le_one] using
      Set.convex_polarSet ({toLp 2 x} : Set (EuclideanSpace ℝ (Fin n)))
  have hy₀_le : inner ℝ y₀ (toLp 2 x) ≤ 1 := by
    exact (convexHull_min hsource_subset hH_convex hy₀)
  have hr_le : inner ℝ r (toLp 2 x) ≤ 0 := by
    rcases hr with ⟨r', hr', rfl⟩
    -- The cone part is homogeneous, so the late-row lemma gives the needed nonpositive bound.
    simpa [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using
      late_cone_dotProduct_nonpos a k hx hr'
  -- Add the convex-hull and cone estimates to obtain the final pairing bound.
  calc
    inner ℝ (y₀ + r) (toLp 2 x) = inner ℝ y₀ (toLp 2 x) + inner ℝ r (toLp 2 x) := by
      rw [inner_add_left]
    _ ≤ 1 := by
      linarith

/-- If every nonnegative multiple of `t` is bounded above by `1`, then
`t` is nonpositive. -/
private lemma nonpos_of_forall_nonneg_smul_le_one
    (t : ℝ)
    (h : ∀ l : ℝ, 0 ≤ l → l * t ≤ 1) :
    t ≤ 0 := by
  -- A positive `t` would be contradicted by testing the inequality at `λ = 2 / t`.
  by_contra ht
  have ht_pos : 0 < t := lt_of_not_ge ht
  have htest : (2 / t) * t ≤ 1 := h (2 / t) (by positivity)
  have hcalc : (2 / t) * t = (2 : ℝ) := by
    field_simp [ht_pos.ne']
  linarith [hcalc, htest]

/-- A Farkas multiplier with the mixed right-hand side produces a point of
the convex-hull-plus-cone description. -/
private lemma row_multiplier_mem_mixed_hull
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (u : Fin m → ℝ)
    (hu_nonneg : 0 ≤ u)
    (hu_bound : u ⬝ᵥ (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0) ≤ 1) :
    toLp 2 (u ᵥ* a) ∈
      convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) +
        (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))) := by
  let early : Fin n → ℝ := fun j : Fin n ↦
    ∑ i : {l : Fin m // l.1 < k}, ((u i.1) * (a i.1 j))
  let late : Fin n → ℝ := fun j : Fin n ↦
    ∑ i : {l : Fin m // k ≤ l.1}, ((u i.1) * (a i.1 j))
  have hsplit : u ᵥ* a = early + late := by
    -- Split the row combination into the early and late index blocks.
    simpa [early, late, Pi.add_apply] using vecMul_split_lt_ge a k u
  have hu_early_bound : ∑ i : {j : Fin m // j.1 < k}, u i.1 ≤ 1 := by
    rw [← dotProduct_mixed_rhs_eq_sum_early k u]
    exact hu_bound
  have hearly :
      toLp 2 early ∈
        convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) := by
    -- The early rows form a convex combination after adding the origin slack.
    exact
      early_row_combination_mem_convexHull a k (fun i ↦ u i.1)
        (fun i ↦ hu_nonneg i.1) hu_early_bound
  have hlate :
      toLp 2 late ∈
        (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))) := by
    -- The late rows contribute only a conic combination.
    exact late_row_combination_mem_cone_image a k (fun i ↦ u i.1) (fun i ↦ hu_nonneg i.1)
  refine Set.mem_add.mpr ⟨toLp 2 early, hearly, toLp 2 late, hlate, ?_⟩
  -- Reassemble the early and late pieces into the original multiplier row combination.
  simpa [early, late] using (congrArg (toLp 2) hsplit).symm

end Matrix

public section

/-- The one-sided polar of the Euclidean image of the feasible region with bounds one
on rows `i.val < k` and zero on rows `k ≤ i.val` is the sum of the convex hull of
the origin and the early rows and the cone generated by the late rows, both realized
in Euclidean space via `WithLp.toLp 2`. -/
theorem polar_mixed_rhs_polyhedron_eq_convexHull_add_cone
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ((toLp 2) '' primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0))ᵒ⊙ =
      convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) +
        (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))) := by
  ext y
  constructor
  · intro hy
    have hvalid :
        is_valid_inequality
          (primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0))
          (WithLp.ofLp y) 1 := by
      exact
        (Matrix.mem_polar_image_polyhedron_iff_valid_inequality
          a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0) y).1 hy
    have hP_nonempty :
        (primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0)).Nonempty := by
      refine ⟨0, ?_⟩
      intro i
      -- The origin satisfies both the `≤ 1` early inequalities and the `≤ 0` late inequalities.
      by_cases hi : i.1 < k
      · simp [Matrix.mulVec, hi]
      · simp [Matrix.mulVec, hi]
    rcases
        (is_valid_inequality.iff_exists_nonneg_row_multiplier
          a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0)
          (WithLp.ofLp y) 1 hP_nonempty).1 hvalid with
      ⟨u, hu_nonneg, hu_eq, hu_bound⟩
    have hu_mem := Matrix.row_multiplier_mem_mixed_hull a k u hu_nonneg hu_bound
    have hy_eq : toLp 2 (u ᵥ* a) = y := by
      -- The Farkas certificate identifies `y` with the row combination `u ᵥ* a`.
      simpa [WithLp.toLp_ofLp] using congrArg (toLp 2) hu_eq
    simpa [hy_eq] using hu_mem
  · intro hy
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
    intro z hz
    rcases hz with ⟨x, hx, rfl⟩
    -- The direct pairing estimate proves the reverse inclusion `Q ⊆ P*`.
    exact Matrix.mixed_hull_pairing_le_one_of_mem_mixed_rhs_polyhedron a k hx hy

/-- The one-sided polar of the sum of the convex hull of the origin and the early rows
and the cone generated by the late rows, both realized in Euclidean space via
`WithLp.toLp 2`, is the Euclidean image of the matrix feasible region with bounds
one on rows `i.val < k` and zero on rows `k ≤ i.val`. -/
theorem polar_convexHull_add_cone_eq_mixed_rhs_polyhedron
    {m n : ℕ} (a : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (convexHull ℝ ({0} ∪ Set.range (fun i : {j : Fin m // j.1 < k} ↦ toLp 2 (a i.1))) +
        (toLp 2 '' Conic.cone ℝ (Set.range (fun i : {j : Fin m // k ≤ j.1} ↦ a i.1))))ᵒ⊙ =
      (toLp 2 '' primal_feasible_region a (fun i : Fin m ↦ if i.1 < k then (1 : ℝ) else 0)) := by
  ext y
  constructor
  · intro hy
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one] at hy
    refine ⟨WithLp.ofLp y, ?_, by simp⟩
    intro i
    by_cases hi : i.1 < k
    · have hrow_mem :
          toLp 2 (a i) ∈
            convexHull ℝ ({0} ∪ Set.range (fun j : {l : Fin m // l.1 < k} ↦ toLp 2 (a j.1))) +
              (toLp 2 '' Conic.cone ℝ (Set.range (fun j : {l : Fin m // k ≤ l.1} ↦ a j.1))) := by
        refine Set.mem_add.mpr ⟨toLp 2 (a i), ?_, 0, ?_, by simp⟩
        · exact
            subset_convexHull ℝ ({0} ∪ Set.range (fun j : {l : Fin m // l.1 < k} ↦ toLp 2 (a j.1)))
              (Or.inr (Set.mem_range_self (⟨i, hi⟩ : {l : Fin m // l.1 < k})))
        · refine ⟨(0 : Fin n → ℝ), Conic.cone_zero_mem, ?_⟩
          simp
      have hineq : inner ℝ y (toLp 2 (a i)) ≤ 1 := hy (toLp 2 (a i)) hrow_mem
      -- Testing the early generators recovers the inhomogeneous inequalities `aⁱ x ≤ 1`.
      have hrow_eval : a i ⬝ᵥ WithLp.ofLp y ≤ 1 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct] using hineq
      simpa [Matrix.mulVec, hi] using hrow_eval
    · have hi_ge : k ≤ i.1 := Nat.le_of_not_gt hi
      have hnonpos : (a *ᵥ WithLp.ofLp y) i ≤ 0 := by
        -- Testing every nonnegative scaling of a late generator forces the homogeneous bound
        -- `aⁱ x ≤ 0`.
        apply Matrix.nonpos_of_forall_nonneg_smul_le_one
        intro l hl
        have hscaled_mem :
            l • toLp 2 (a i) ∈
              convexHull ℝ ({0} ∪ Set.range (fun j : {r : Fin m // r.1 < k} ↦ toLp 2 (a j.1))) +
                (toLp 2 '' Conic.cone ℝ (Set.range (fun j : {r : Fin m // k ≤ r.1} ↦ a j.1))) := by
          refine Set.mem_add.mpr ⟨0, ?_, l • toLp 2 (a i), ?_, by simp⟩
          · exact
              subset_convexHull ℝ
                ({0} ∪ Set.range (fun j : {r : Fin m // r.1 < k} ↦ toLp 2 (a j.1)))
                (Or.inl rfl)
          · have hbase :
                a i ∈ Conic.cone ℝ (Set.range (fun j : {r : Fin m // k ≤ r.1} ↦ a j.1)) := by
              exact Conic.subset_cone (R := ℝ) _
                (Set.mem_range_self (⟨i, hi_ge⟩ : {r : Fin m // k ≤ r.1}))
            refine ⟨l • a i, Conic.cone_smul_mem hbase hl, ?_⟩
            simp
        have hineq : inner ℝ y (l • toLp 2 (a i)) ≤ 1 := hy (l • toLp 2 (a i)) hscaled_mem
        have hscaled_eval₀ : (l • a i) ⬝ᵥ WithLp.ofLp y ≤ 1 := by
          simpa [EuclideanSpace.inner_eq_star_dotProduct] using hineq
        have hscaled_eval : l * (a i ⬝ᵥ WithLp.ofLp y) ≤ 1 := by
          simpa [dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc] using hscaled_eval₀
        simpa [Matrix.mulVec] using hscaled_eval
      simpa [primal_feasible_region, hi] using hnonpos
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
    intro z hz
    -- The same pairing estimate also gives the inclusion `P ⊆ Q*`.
    simpa [real_inner_comm] using
      Matrix.mixed_hull_pairing_le_one_of_mem_mixed_rhs_polyhedron a k hx hz

namespace is_polyhedron

variable {n : ℕ} {P : Set (Fin n → ℝ)}

/-- The Euclidean realization of a polyhedron containing zero admits a matrix presentation
with right-hand sides one on the first block of rows and zero on the second block.
The two blocks normalize the positive bounds and retain the homogeneous inequalities. -/
theorem exists_mixed_rhs_euclidean (hP : is_polyhedron P) (h0 : 0 ∈ P) :
    ∃ m : ℕ, ∃ A : Matrix (Fin m) (Fin n) ℝ, ∃ k : ℕ,
      P.toEuclidean =
        WithLp.toLp 2 '' primal_feasible_region A (fun i : Fin m ↦ if i.1 < k then 1 else 0) := by
  rcases is_polyhedron_iff.mp hP with ⟨m, A, b, rfl⟩
  have hb_nonneg : ∀ i : Fin m, 0 ≤ b i := by
    intro i
    have hi := (mem_primal_feasible_region_iff A b 0).mp h0 i
    simpa [Matrix.mulVec] using hi
  let earlyRows : Matrix (Fin m) (Fin n) ℝ :=
    fun i ↦ if b i = 0 then 0 else (b i)⁻¹ • A i
  let lateRows : Matrix (Fin m) (Fin n) ℝ :=
    fun i ↦ if b i = 0 then A i else 0
  let mixedRows : Matrix (Fin (m + m)) (Fin n) ℝ :=
    Fin.append earlyRows lateRows
  refine ⟨m + m, mixedRows, m, ?_⟩
  rw [Set.toEuclidean_eq_toLp_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hx' := (mem_primal_feasible_region_iff A b x).mp hx
    apply (mem_primal_feasible_region_iff _ _ x).mpr
    -- Original inequalities imply both the normalized and homogeneous blocks.
    intro i
    by_cases hi : i.1 < m
    · let j : Fin m := ⟨i.1, hi⟩
      have hij : Fin.castAdd m j = i := by
        ext
        simp [j]
      have hrow : mixedRows (Fin.castAdd m j) = earlyRows j := by
        exact Fin.append_left earlyRows lateRows j
      by_cases hb : b j = 0
      · rw [← hij]
        have heval : (mixedRows *ᵥ x) (Fin.castAdd m j) = 0 := by
          rw [Matrix.mulVec, hrow]
          simp [earlyRows, hb]
        simp [heval]
      · have hb_pos : 0 < b j := lt_of_le_of_ne (hb_nonneg j) (Ne.symm hb)
        have hxj : (A *ᵥ x) j ≤ b j := hx' j
        have hmul :
            (b j)⁻¹ * ((A *ᵥ x) j) ≤ (b j)⁻¹ * b j :=
          mul_le_mul_of_nonneg_left hxj (inv_nonneg.mpr (hb_nonneg j))
        have hscaled : (b j)⁻¹ * ((A *ᵥ x) j) ≤ 1 := by
          simpa [hb_pos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul
        rw [← hij]
        have heval : (mixedRows *ᵥ x) (Fin.castAdd m j) = (b j)⁻¹ * ((A *ᵥ x) j) := by
          rw [Matrix.mulVec, hrow, Matrix.mulVec]
          calc
            (earlyRows j) ⬝ᵥ x = (((b j)⁻¹ : ℝ) • A j) ⬝ᵥ x := by simp [earlyRows, hb]
            _ = (b j)⁻¹ * (A j ⬝ᵥ x) := by
              simp [smul_eq_mul]
            _ = (b j)⁻¹ * ((A *ᵥ x) j) := by rw [Matrix.mulVec]
        rw [heval]
        simpa using hscaled
    · have hi_ge : m ≤ i.1 := Nat.le_of_not_gt hi
      let j : Fin m := ⟨i.1 - m, by omega⟩
      have hij : Fin.natAdd m j = i := by
        ext
        simp [j, hi_ge]
      have hrow : mixedRows (Fin.natAdd m j) = lateRows j := by
        simpa [mixedRows] using (Fin.append_right earlyRows lateRows j)
      by_cases hb : b j = 0
      · have hxj : (A *ᵥ x) j ≤ 0 := by
          simpa [hb] using hx' j
        rw [← hij]
        have heval : (mixedRows *ᵥ x) (Fin.natAdd m j) = (A *ᵥ x) j := by
          rw [Matrix.mulVec, hrow, Matrix.mulVec]
          simp [lateRows, hb]
        rw [heval]
        simpa using hxj
      · rw [← hij]
        have heval : (mixedRows *ᵥ x) (Fin.natAdd m j) = 0 := by
          rw [Matrix.mulVec, hrow]
          simp [lateRows, hb]
        have hrhs : (fun j : Fin (m + m) ↦ if j.1 < m then (1 : ℝ) else 0) (Fin.natAdd m j) = 0 := by
          simp
        rw [hrhs]
        exact le_of_eq heval
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    have hx' := (mem_primal_feasible_region_iff _ _ x).mp hx
    apply (mem_primal_feasible_region_iff A b x).mpr
    -- The doubled-row system recovers the original inequalities row by row.
    intro i
    by_cases hb : b i = 0
    · have hlate : (A *ᵥ x) i ≤ 0 := by
        have hrow : mixedRows (Fin.natAdd m i) = lateRows i := by
          simpa [mixedRows] using (Fin.append_right earlyRows lateRows i)
        have hlate' := hx' (Fin.natAdd m i)
        have heval : (mixedRows *ᵥ x) (Fin.natAdd m i) = (A *ᵥ x) i := by
          rw [Matrix.mulVec, hrow, Matrix.mulVec]
          simp [lateRows, hb]
        have hrhs : (fun j : Fin (m + m) ↦ if j.1 < m then (1 : ℝ) else 0) (Fin.natAdd m i) = 0 := by
          simp
        exact (by rwa [heval, hrhs] at hlate')
      simpa [hb] using hlate
    · have hb_pos : 0 < b i := lt_of_le_of_ne (hb_nonneg i) (Ne.symm hb)
      have hearly : (b i)⁻¹ * ((A *ᵥ x) i) ≤ 1 := by
        have hrow : mixedRows (Fin.castAdd m i) = earlyRows i := by
          exact Fin.append_left earlyRows lateRows i
        have hearly' := hx' (Fin.castAdd m i)
        have heval : (mixedRows *ᵥ x) (Fin.castAdd m i) = (b i)⁻¹ * ((A *ᵥ x) i) := by
          rw [Matrix.mulVec, hrow, Matrix.mulVec]
          calc
            (earlyRows i) ⬝ᵥ x = (((b i)⁻¹ : ℝ) • A i) ⬝ᵥ x := by simp [earlyRows, hb]
            _ = (b i)⁻¹ * (A i ⬝ᵥ x) := by
              simp [smul_eq_mul]
            _ = (b i)⁻¹ * ((A *ᵥ x) i) := by rw [Matrix.mulVec]
        have hrhs : (fun j : Fin (m + m) ↦ if j.1 < m then (1 : ℝ) else 0) (Fin.castAdd m i) = 1 := by
          simp
        exact (by rwa [heval, hrhs] at hearly')
      have hmul :
          (b i) * ((b i)⁻¹ * ((A *ᵥ x) i)) ≤ (b i) * 1 :=
        mul_le_mul_of_nonneg_left hearly hb_pos.le
      simpa [hb_pos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul

/-- The bipolar of the Euclidean realization of a polyhedron containing zero equals that
realization. -/
theorem polarSet_polarSet_eq (hP : is_polyhedron P) (h0 : 0 ∈ P) :
    (P.toEuclideanᵒ⊙)ᵒ⊙ = P.toEuclidean := by
  obtain ⟨m, A, k, hP'⟩ := hP.exists_mixed_rhs_euclidean h0
  rw [hP', polar_mixed_rhs_polyhedron_eq_convexHull_add_cone A k,
    polar_convexHull_add_cone_eq_mixed_rhs_polyhedron A k]

/-- The polar of the Euclidean realization of a polyhedron containing zero is bounded
exactly when zero lies in the interior of that realization. -/
theorem isBounded_polarSet_iff_zero_mem_interior (hP : is_polyhedron P) (h0 : 0 ∈ P) :
    Bornology.IsBounded (P.toEuclideanᵒ⊙) ↔ 0 ∈ interior P.toEuclidean := by
  constructor
  · intro hbounded
    have hpp : (P.toEuclideanᵒ⊙)ᵒ⊙ = P.toEuclidean := hP.polarSet_polarSet_eq h0
    rcases Bornology.IsBounded.subset_ball hbounded (0 : EuclideanSpace ℝ (Fin n)) with ⟨R, hR⟩
    have hRpos : 0 < R := by
      have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball 0 R :=
        hR (Set.zero_mem_polarSet P.toEuclidean)
      simpa [mem_ball_zero_iff] using hzero
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R⁻¹ ⊆ P.toEuclidean := by
      intro x hx
      have hxpp : x ∈ (P.toEuclideanᵒ⊙)ᵒ⊙ := by
        rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
        intro y hy
        have hyR : ‖y‖ < R := by
          have : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := hR hy
          simpa [mem_ball_zero_iff] using this
        have hxR : ‖x‖ < R⁻¹ := by simpa [mem_ball_zero_iff] using hx
        have hprod : ‖y‖ * ‖x‖ < 1 := by
          have hlt : ‖y‖ * ‖x‖ < R * R⁻¹ :=
            mul_lt_mul_of_nonneg_of_pos hyR hxR.le (norm_nonneg _) (inv_pos.mpr hRpos)
          simpa [hRpos.ne', mul_inv_cancel₀] using hlt
        have hinner : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        exact le_trans hinner (by simpa only [mul_comm] using hprod.le)
      simpa [hpp] using hxpp
    -- A positive-radius ball inside `P.toEuclidean` places `0` in the interior.
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    exact ⟨R⁻¹, inv_pos.mpr hRpos, hball⟩
  · intro hInterior
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hInterior) with ⟨ε, hεpos, hε⟩
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).2 ?_
    refine ⟨2 / ε, ?_⟩
    intro y hy
    by_cases hy0 : y = 0
    · have hnonneg : 0 ≤ 2 / ε := by positivity
      simpa [hy0, mem_closedBall_zero_iff] using hnonneg
    · have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let t : ℝ := ε / 2 / ‖y‖
      have ht_pos : 0 < t := by
        dsimp [t]
        positivity
      have ht_mem : t • y ∈ P.toEuclidean := by
        have hnorm : ‖t • y‖ = ε / 2 := by
          calc
            ‖t • y‖ = |t| * ‖y‖ := by simpa [Real.norm_eq_abs] using norm_smul t y
            _ = t * ‖y‖ := by rw [abs_of_pos ht_pos]
            _ = ε / 2 := by
              dsimp [t]
              field_simp [hy_norm_pos.ne']
        have hhalf : ε / 2 < ε := by linarith
        apply hε
        rw [mem_ball_zero_iff, hnorm]
        exact hhalf
      have hpolar : inner ℝ y (t • y) ≤ 1 := Set.mem_polarSet_iff_forall_inner_left_le_one.mp hy _ ht_mem
      have htnorm : t * ‖y‖ = ε / 2 := by
        dsimp [t]
        field_simp [hy_norm_pos.ne']
      have hscaled : inner ℝ y (t • y) = (ε / 2) * ‖y‖ := by
        calc
          inner ℝ y (t • y) = t * (‖y‖ * ‖y‖) := by rw [real_inner_smul_self_right]
          _ = (t * ‖y‖) * ‖y‖ := by ring
          _ = (ε / 2) * ‖y‖ := by rw [htnorm]
      have hy_bound : ‖y‖ ≤ 2 / ε := by
        rw [hscaled] at hpolar
        have hmul : ε * ‖y‖ ≤ 2 := by nlinarith
        exact (le_div_iff₀ hεpos).2 <| by simpa [mul_comm] using hmul
      simpa [mem_closedBall_zero_iff] using hy_bound

/-- The affine hull of the polar of a polyhedron containing zero is the affine subspace
through zero whose direction is the orthogonal complement of the Euclidean realization
of the lineality submodule. -/
theorem affineSpan_polarSet_eq (hP : is_polyhedron P) (h0 : 0 ∈ P) :
    affineSpan ℝ (P.toEuclideanᵒ⊙) =
      ((linealitySubmodule ℝ P).toEuclideanᗮ).toAffineSubspace := by
  have h0e : 0 ∈ P.toEuclidean := ⟨0, h0, by simp⟩
  have hlin : linealitySubmodule ℝ P.toEuclidean = (linealitySubmodule ℝ P).toEuclidean :=
    linealitySubmodule_image_linearEquiv (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv P
  have horth := Set.linealitySubmodule_eq_orthogonal_direction_polarSet h0e
    (hP.polarSet_polarSet_eq h0)
  rw [hlin] at horth
  have hdir : (affineSpan ℝ (P.toEuclideanᵒ⊙)).direction =
      (linealitySubmodule ℝ P).toEuclideanᗮ := by
    rw [horth, Submodule.orthogonal_orthogonal]
  apply AffineSubspace.ext_of_direction_eq (by
    simpa only [Submodule.toAffineSubspace_direction] using hdir)
  exact ⟨0, subset_affineSpan ℝ _ (Set.zero_mem_polarSet _), by simp⟩

/-- In `ℝ^n`, the affine hull of the polar of a polyhedron containing zero has dimension
`n` minus the dimension of the polyhedron's lineality submodule. -/
theorem finrank_affineSpan_polarSet (hP : is_polyhedron P) (h0 : 0 ∈ P) :
    Module.finrank ℝ (affineSpan ℝ (P.toEuclideanᵒ⊙)).direction =
      n - Module.finrank ℝ (linealitySubmodule ℝ P) := by
  have hdir : (affineSpan ℝ (P.toEuclideanᵒ⊙)).direction =
      (linealitySubmodule ℝ P).toEuclideanᗮ := by
    simpa only [Submodule.toAffineSubspace_direction] using
      congrArg AffineSubspace.direction (hP.affineSpan_polarSet_eq h0)
  have hlinfin : Module.finrank ℝ (linealitySubmodule ℝ P).toEuclidean =
      Module.finrank ℝ (linealitySubmodule ℝ P) :=
    LinearEquiv.finrank_map_eq (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
      (linealitySubmodule ℝ P)
  have hsum := EuclideanSpace.finrank_add_finrank_orthogonal (linealitySubmodule ℝ P).toEuclidean
  rw [hdir]
  omega

end is_polyhedron
