/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process
public import ReasLib.Analysis.Convex.WithTopFunction
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Infimal images under convex processes

The infimal image of a function valued in `WithTop ℝ` takes the conditional
infimum over each inverse fiber of a convex process. Empty fibers and value sets
unbounded below both give positive infinity.

For a convex input function, convexity of the infimal image is equivalent to
lower boundedness of the inverse-fiber values at convex combinations of points
with finite epigraph heights. An equivalent formulation uses convexity of the
finite-height domain and lower boundedness on that domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

open scoped Pointwise


namespace ConvexProcess

/-- The infimal image of `f` under `A` takes the conditional infimum of `f` on each
inverse fiber of `A`. Empty or unbounded-below inverse-fiber value sets give `⊤`. -/
noncomputable def infPreimage {m n : ℕ} (A : ConvexProcess m n) (f : (Fin m → ℝ) → WithTop ℝ) :
    (Fin n → ℝ) → WithTop ℝ :=
  fun x => sInf (f '' A.inverseMap x)

/-- A strict finite upper bound on `f u` produces a real epigraph
height below that bound. -/
private lemma exists_real_le_of_lt_coe {m : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) {u : Fin m → ℝ} {R : ℝ}
    (h : f u < (R : WithTop ℝ)) :
    ∃ s : ℝ, f u ≤ (s : WithTop ℝ) ∧ s < R := by
  -- A point strictly below a finite height cannot be `⊤`, so its `untop` is a real witness.
  have hfinite : f u ≠ ⊤ := ne_of_lt (lt_trans h (by simp))
  refine ⟨(f u).untop hfinite, ?_, ?_⟩
  · -- The chosen real height is exactly the finite value of `f u`.
    rw [WithTop.coe_untop _ hfinite]
  · -- Converting back from `WithTop` gives the desired strict real inequality.
    exact (WithTop.untop_lt_iff hfinite).2 h

/-- If the inverse-fiber image of `f` is not bounded below, then
the `WithTop` infimum defining `infPreimage` is forced to be `⊤`. -/
lemma infPreimage_eq_top_of_not_bddBelow {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n) {x : Fin n → ℝ}
    (hNotBddBelow : ¬ BddBelow (f '' A.inverseMap x)) :
    infPreimage A f x = (⊤ : WithTop ℝ) :=
  WithTop.sInf_of_not_bddBelow hNotBddBelow

/-- Any finite epigraph point of `infPreimage A f` forces the
corresponding inverse-fiber image of `f` to be bounded below. -/
lemma bddBelow_of_mem_infPreimage_epigraph {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    {x : Fin n → ℝ} {r : ℝ}
    (hx : (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) :
    BddBelow (f '' A.inverseMap x) := by
  by_contra hS_bddBelow
  have hInfLe : infPreimage A f x ≤ (r : WithTop ℝ) := by
    -- Unfold epigraph membership to expose the infimum bound.
    simpa [WithTopConvexAnalysis.epigraph] using hx
  have hTopLe : (⊤ : WithTop ℝ) ≤ (r : WithTop ℝ) := by
    have hTop :
        infPreimage A f x = (⊤ : WithTop ℝ) :=
      infPreimage_eq_top_of_not_bddBelow
        (f := f) (A := A) (x := x) hS_bddBelow
    rw [hTop] at hInfLe
    exact hInfLe
  -- A finite real height cannot dominate `⊤`, so the image set must have been bounded below.
  simp at hTopLe

/-- If a convex-combination inverse fiber is not bounded below,
then any two finite endpoint epigraph points witness failure of convexity for `infPreimage A f`. -/
private lemma not_convex_infPreimage_of_unbounded_combo {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ}
    (hx₁ : (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (hx₂ : (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hNotBdd :
      ¬ BddBelow (f '' A.inverseMap (a • x₁ + b • x₂))) :
    ¬ WithTopConvexAnalysis.IsConvex (infPreimage A f) := by
  intro hConvex
  have hConvexMem := (convex_iff_add_mem).1 hConvex
  have hCombo :
      ((a • x₁ + b • x₂, a * r₁ + b * r₂) : (Fin n → ℝ) × ℝ) ∈
        WithTopConvexAnalysis.epigraph (infPreimage A f) := by
    -- Convexity of the epigraph would force the weighted combination of the endpoint epigraph
    -- points back into the epigraph.
    simpa [Prod.smul_mk, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hConvexMem hx₁ hx₂ ha hb hab
  -- But a non-bounded-below midpoint fiber makes every finite real height impossible there.
  exact hNotBdd (bddBelow_of_mem_infPreimage_epigraph f A hCombo)

/-- Every finite epigraph point of `infPreimage A f` admits an
almost-minimizing source point in the inverse fiber. -/
private lemma exists_fiber_epigraph_lt_add {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    {x : Fin n → ℝ} {r ε : ℝ}
    (hx : (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) (hε : 0 < ε) :
    ∃ u, ∃ s : ℝ, u ∈ A.inverseMap x ∧ f u ≤ (s : WithTop ℝ) ∧ s < r + ε := by
  classical
  let S : Set (WithTop ℝ) := f '' A.inverseMap x
  have hInfLe : sInf S ≤ (r : WithTop ℝ) := by
    -- Reuse the epigraph inequality after naming the inverse-fiber image set.
    simpa [WithTopConvexAnalysis.epigraph, infPreimage, S] using hx
  have hS_bddBelow : BddBelow S :=
    bddBelow_of_mem_infPreimage_epigraph f A hx
  have hS_glb : IsGLB S (sInf S) := WithTop.isGLB_sInf' hS_bddBelow
  have hInfLt : sInf S < ((r + ε : ℝ) : WithTop ℝ) := by
    -- Move the finite bound upward by `ε` to obtain a strict inequality for the infimum.
    have hr_lt : (r : WithTop ℝ) < ((r + ε : ℝ) : WithTop ℝ) := by
      exact_mod_cast (show r < r + ε by linarith)
    exact lt_of_le_of_lt hInfLe hr_lt
  rcases (isGLB_lt_iff hS_glb).1 hInfLt with ⟨y, hyS, hyLt⟩
  rcases hyS with ⟨u, hu, rfl⟩
  -- Convert the strict `WithTop` estimate on `f u` into a real epigraph height.
  rcases exists_real_le_of_lt_coe f hyLt with ⟨s, hs_le, hs_lt⟩
  exact ⟨u, s, hu, hs_le, hs_lt⟩

/-- Inverse fibers are stable under convex combinations of source
points and targets. -/
private lemma combo_mem_inverseMap {m n : ℕ} (A : ConvexProcess m n)
    {u₁ u₂ : Fin m → ℝ} {x₁ x₂ : Fin n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu₁ : u₁ ∈ A.inverseMap x₁) (hu₂ : u₂ ∈ A.inverseMap x₂) :
    a • u₁ + b • u₂ ∈ A.inverseMap (a • x₁ + b • x₂) := by
  rw [← A.inverse_toSetValued] at hu₁ hu₂ ⊢
  exact combo_mem_fibers A.inverse ha hb hab hu₁ hu₂

/-- Combining two finite epigraph points yields an `ε`-approximate
epigraph point over the convex combination. -/
private lemma infPreimage_combo_lt_add {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n)
    {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b ε : ℝ}
    (hx₁ : (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (hx₂ : (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε)
    (hBdd :
      BddBelow (f '' A.inverseMap (a • x₁ + b • x₂))) :
    infPreimage A f (a • x₁ + b • x₂) < ((a * r₁ + b * r₂ + ε : ℝ) : WithTop ℝ) := by
  rcases exists_fiber_epigraph_lt_add f A hx₁ hε with
    ⟨u₁, s₁, hu₁, hs₁_le, hs₁_lt⟩
  rcases exists_fiber_epigraph_lt_add f A hx₂ hε with
    ⟨u₂, s₂, hu₂, hs₂_le, hs₂_lt⟩
  have hf_convex := (convex_iff_add_mem).1 hf
  have hP₁ : ((u₁, s₁) : (Fin m → ℝ) × ℝ) ∈ WithTopConvexAnalysis.epigraph f := by
    -- The almost-minimizer comes with a real epigraph height for `f`.
    simpa [WithTopConvexAnalysis.epigraph] using hs₁_le
  have hP₂ : ((u₂, s₂) : (Fin m → ℝ) × ℝ) ∈ WithTopConvexAnalysis.epigraph f := by
    -- The second source witness is handled the same way.
    simpa [WithTopConvexAnalysis.epigraph] using hs₂_le
  have hCombo_epi :
      ((a • u₁ + b • u₂, a * s₁ + b * s₂) : (Fin m → ℝ) × ℝ) ∈ WithTopConvexAnalysis.epigraph f := by
    simpa [Prod.smul_mk, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hf_convex hP₁ hP₂ ha hb hab
  have hu_combo :
      a • u₁ + b • u₂ ∈ A.inverseMap (a • x₁ + b • x₂) :=
    combo_mem_inverseMap A ha hb hab hu₁ hu₂
  have hHeight_lt : a * s₁ + b * s₂ < a * r₁ + b * r₂ + ε := by
    -- The endpoint estimates combine linearly, and `a + b = 1` absorbs the repeated `ε`.
    by_cases ha_zero : a = 0
    · have hb_one : b = 1 := by linarith
      simpa [ha_zero, hb_one] using hs₂_lt
    · by_cases hb_zero : b = 0
      · have ha_one : a = 1 := by linarith
        simpa [hb_zero, ha_one] using hs₁_lt
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using ha_zero)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hb_zero)
        have hScaled :
            a * s₁ + b * s₂ < a * (r₁ + ε) + b * (r₂ + ε) := by
          gcongr
        nlinarith [hScaled, hab]
  have hValue_lt :
      f (a • u₁ + b • u₂) < ((a * r₁ + b * r₂ + ε : ℝ) : WithTop ℝ) := by
    -- First place the combined source point in the epigraph of `f`, then compare heights.
    have hValue_le :
        f (a • u₁ + b • u₂) ≤ ((a * s₁ + b * s₂ : ℝ) : WithTop ℝ) := by
      simpa [WithTopConvexAnalysis.epigraph, Prod.smul_mk, add_comm, add_left_comm, add_assoc, mul_comm,
        mul_left_comm, mul_assoc] using hCombo_epi
    exact lt_of_le_of_lt hValue_le (by exact_mod_cast hHeight_lt)
  have hMember :
      f (a • u₁ + b • u₂) ∈ f '' A.inverseMap (a • x₁ + b • x₂) :=
    Set.mem_image_of_mem f hu_combo
  have hInfLe :
      infPreimage A f (a • x₁ + b • x₂) ≤ f (a • u₁ + b • u₂) := by
    -- Once the combined image set is bounded below, its infimum lies below every explicit member.
    exact (WithTop.isGLB_sInf' hBdd).1 hMember
  -- Compare the infimum with the explicit combined witness and then use the height estimate.
  exact lt_of_le_of_lt hInfLe hValue_lt

/-- A `WithTop ℝ` value that lies below every finite perturbation
of a real bound is already below that bound. -/
private lemma withTop_le_of_forall_pos_add {y : WithTop ℝ} {r : ℝ}
    (h : ∀ ε > 0, y < ((r + ε : ℝ) : WithTop ℝ)) :
    y ≤ (r : WithTop ℝ) := by
  by_cases hTop : y = ⊤
  · -- The top element cannot be strictly below any finite real height.
    exfalso
    have hFalse := h 1 zero_lt_one
    simp [hTop] at hFalse
  · -- Once `y` is finite, reduce to the usual real `ε`-argument.
    have hyEq : y = ((y.untop hTop : ℝ) : WithTop ℝ) := by
      exact (WithTop.coe_untop y hTop).symm
    have hltAll :
        ∀ ε > 0, y.untop hTop < r + ε := by
      intro ε hε
      have hyLt := h ε hε
      rw [hyEq] at hyLt
      simpa using hyLt
    rw [hyEq]
    by_contra hy_gt
    have hy_gt_real : r < y.untop hTop := by
      simpa using hy_gt
    let ε : ℝ := (y.untop hTop - r) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    have hyLt := hltAll ε hε
    dsimp [ε] at hyLt
    linarith

/-- A global lower bound on every inverse-fiber image implies the
localized lower-boundedness hypothesis needed for convex combinations of finite epigraph points. -/
private lemma combo_bddBelow_of_fiberwise {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    (hBdd : ∀ x, BddBelow (f '' A.inverseMap x)) :
    ∀ {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ},
      (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
        (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
          0 ≤ a → 0 ≤ b → a + b = 1 →
            BddBelow (f '' A.inverseMap (a • x₁ + b • x₂)) := by
  intro x₁ x₂ r₁ r₂ a b _ _ _ _ _
  -- The stronger fiberwise hypothesis already supplies the bound at the combined target point.
  exact hBdd (a • x₁ + b • x₂)

/-- The standard epigraph proof works once every inverse-fiber
image of `f` is bounded below. -/
private lemma convex_infPreimage_of_fiberwise_bddBelow {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n)
    (hBdd : ∀ x, BddBelow (f '' A.inverseMap x)) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) := by
  -- Check convexity directly on the epigraph of `infPreimage A f`.
  rw [WithTopConvexAnalysis.IsConvex, convex_iff_add_mem]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨x₁, r₁⟩
  rcases p₂ with ⟨x₂, r₂⟩
  change
    infPreimage A f (a • x₁ + b • x₂) ≤
      ((a * r₁ + b * r₂ : ℝ) : WithTop ℝ)
  -- The `ε`-approximate witness lemma applies because the midpoint inverse-fiber image is
  -- bounded below by hypothesis.
  exact withTop_le_of_forall_pos_add <| by
    intro ε hε
    exact infPreimage_combo_lt_add f hf A hp₁ hp₂ ha hb hab hε
      (hBdd (a • x₁ + b • x₂))

/-- If `infPreimage A f` were convex, then every convex
combination of two finite epigraph points would have inverse-fiber image bounded below. -/
private lemma bddBelow_combo_of_convex_infPreimage {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ}
    (hConvex : WithTopConvexAnalysis.IsConvex (infPreimage A f))
    (hx₁ : (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (hx₂ : (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    BddBelow (f '' A.inverseMap (a • x₁ + b • x₂)) := by
  -- Any failure of lower boundedness at the convex combination would contradict convexity via the
  -- previously proved obstruction lemma.
  by_contra hNotBdd
  exact
    not_convex_infPreimage_of_unbounded_combo f A hx₁ hx₂ ha hb hab hNotBdd
      hConvex

/-- To prove convexity of `infPreimage A f`, it is enough to know
that each convex combination of two finite epigraph points has inverse-fiber image bounded below. -/
private lemma convex_infPreimage_of_combo_bddBelow {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n)
    (hComboBdd :
      ∀ {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ},
        (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
          (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
            0 ≤ a → 0 ≤ b → a + b = 1 →
              BddBelow (f '' A.inverseMap (a • x₁ + b • x₂))) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) := by
  -- Check convexity on finite epigraph points and invoke the localized lower-boundedness
  -- hypothesis exactly where the `ε`-argument needs it.
  rw [WithTopConvexAnalysis.IsConvex, convex_iff_add_mem]
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases p₁ with ⟨x₁, r₁⟩
  rcases p₂ with ⟨x₂, r₂⟩
  change
    infPreimage A f (a • x₁ + b • x₂) ≤
      ((a * r₁ + b * r₂ : ℝ) : WithTop ℝ)
  -- Once the combined inverse fiber is known to be bounded below, the existing approximate-witness
  -- estimate closes the convexity inequality.
  exact withTop_le_of_forall_pos_add <| by
    intro ε hε
    exact infPreimage_combo_lt_add f hf A hp₁ hp₂ ha hb hab hε
      (hComboBdd (x₁ := x₁) (x₂ := x₂) (r₁ := r₁) (r₂ := r₂)
        (a := a) (b := b) hp₁ hp₂ ha hb hab)

/-- For a convex function, its infimal image is convex exactly when the inverse-fiber value
sets at convex combinations of finite epigraph points are bounded below. -/
lemma convex_infPreimage_iff_combo_bddBelow {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) ↔
      ∀ {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ},
        (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
          (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
            0 ≤ a → 0 ≤ b → a + b = 1 →
              BddBelow (f '' A.inverseMap (a • x₁ + b • x₂)) := by
  constructor
  · intro hConvex x₁ x₂ r₁ r₂ a b hx₁ hx₂ ha hb hab
    -- Convexity forces the midpoint epigraph point to exist, so the inverse-fiber image there
    -- must be bounded below.
    exact
      bddBelow_combo_of_convex_infPreimage f A hConvex hx₁ hx₂ ha hb hab
  · intro hComboBdd
    -- Conversely, the localized lower-boundedness hypothesis is exactly the input needed by the
    -- existing `ε`-approximation proof of convexity.
    exact convex_infPreimage_of_combo_bddBelow f hf A hComboBdd

/-- Uniform convexity of infimal images would force lower boundedness on inverse-fiber
value sets at every convex combination of two finite epigraph points. -/
private lemma combo_bddBelow_of_uniform_convexity :
    (∀ {n : ℕ} (f : (Fin n → ℝ) → WithTop ℝ) (_hf : WithTopConvexAnalysis.IsConvex f)
      (A : ConvexProcess n n),
      WithTopConvexAnalysis.IsConvex (infPreimage A f)) →
      ∀ {n : ℕ} (f : (Fin n → ℝ) → WithTop ℝ) (_hf : WithTopConvexAnalysis.IsConvex f)
        (A : ConvexProcess n n) {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ},
        (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
          (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
            0 ≤ a → 0 ≤ b → a + b = 1 →
              BddBelow (f '' A.inverseMap (a • x₁ + b • x₂)) := by
  intro hUniversal n f hf A x₁ x₂ r₁ r₂ a b hx₁ hx₂ ha hb hab
  -- Specialize the claimed universal theorem schema to the current convex-data instance.
  have hConvex : WithTopConvexAnalysis.IsConvex (infPreimage A f) :=
    hUniversal (n := n) f hf A
  -- The already-proved converse obstruction then recovers the missing bounded-below condition.
  exact bddBelow_combo_of_convex_infPreimage f A hConvex hx₁ hx₂ ha hb hab

/-- One nonconvex infimal image of a convex function refutes uniform convexity of such images. -/
private lemma not_uniform_convexity_of_counterexample
    (hCounterexample :
      ∃ (n : ℕ) (f : (Fin n → ℝ) → WithTop ℝ) (_hf : WithTopConvexAnalysis.IsConvex f)
        (A : ConvexProcess n n),
          ¬ WithTopConvexAnalysis.IsConvex (infPreimage A f)) :
    ¬ (∀ {n : ℕ} (f : (Fin n → ℝ) → WithTop ℝ) (_hf : WithTopConvexAnalysis.IsConvex f)
        (A : ConvexProcess n n), WithTopConvexAnalysis.IsConvex (infPreimage A f)) := by
  intro hUniversal
  -- Unpack the counterexample data and specialize the putative universal theorem to it.
  rcases hCounterexample with ⟨n, f, hf, A, hNotConvex⟩
  exact hNotConvex (hUniversal (n := n) f hf A)

/-- If `infPreimage A f` is convex, then the set of target points
admitting a finite epigraph height is convex, and every such target has lower-bounded inverse-fiber
image under `f`. -/
private lemma finiteEpigraphDomain_and_bddBelow_of_convex {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    (hConvex : WithTopConvexAnalysis.IsConvex (infPreimage A f)) :
    Convex ℝ {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} ∧
      ∀ x : Fin n → ℝ,
        (∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) →
          BddBelow (f '' A.inverseMap x) := by
  constructor
  · -- Project the convex epigraph to the target space by keeping the finite heights explicit.
    rw [convex_iff_add_mem]
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    rcases hx₁ with ⟨r₁, hr₁⟩
    rcases hx₂ with ⟨r₂, hr₂⟩
    have hConvexMem := (convex_iff_add_mem).1 hConvex
    refine ⟨a * r₁ + b * r₂, ?_⟩
    -- Convexity of the epigraph produces a finite height over the convex combination target.
    simpa [Prod.smul_mk, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm,
      mul_assoc] using hConvexMem hr₁ hr₂ ha hb hab
  · intro x hx
    rcases hx with ⟨r, hr⟩
    -- Any finite epigraph witness forces the corresponding inverse-fiber image to be bounded
    -- below.
    exact bddBelow_of_mem_infPreimage_epigraph f A hr

/-- For a convex function, lower boundedness on inverse fibers at combinations of finite
epigraph points implies convexity of the finite-height domain and lower boundedness
on every inverse fiber over that domain. -/
private lemma finiteEpigraphDomain_and_bddBelow_of_combo {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n)
    (hComboBdd :
      ∀ {x₁ x₂ : Fin n → ℝ} {r₁ r₂ a b : ℝ},
        (x₁, r₁) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
          (x₂, r₂) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f) →
            0 ≤ a → 0 ≤ b → a + b = 1 →
              BddBelow (f '' A.inverseMap (a • x₁ + b • x₂))) :
    Convex ℝ {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} ∧
      ∀ x : Fin n → ℝ,
        (∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) →
          BddBelow (f '' A.inverseMap x) := by
  -- First recover convexity of `infPreimage A f` from the localized lower-boundedness premise.
  have hConvex : WithTopConvexAnalysis.IsConvex (infPreimage A f) :=
    convex_infPreimage_of_combo_bddBelow f hf A hComboBdd
  -- Then reuse the convex-case consequence already isolated just above.
  exact finiteEpigraphDomain_and_bddBelow_of_convex f A hConvex

/-- For a convex function, its infimal image is convex exactly when the finite-height domain
is convex and the inverse-fiber value sets over that domain are bounded below. -/
lemma convex_infPreimage_iff_finiteDomain_bddBelow {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) ↔
      Convex ℝ {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} ∧
        ∀ x : Fin n → ℝ,
          (∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) →
            BddBelow (f '' A.inverseMap x) := by
  constructor
  · intro hConvex
    -- The forward implication is exactly the convex-case consequence already proved above.
    exact finiteEpigraphDomain_and_bddBelow_of_convex f A hConvex
  · rintro ⟨hFiniteDomainConvex, hBddOnFiniteDomain⟩
    -- Recover the localized bounded-below premise by keeping the convex-combination target inside
    -- the finite-epigraph domain.
    apply convex_infPreimage_of_combo_bddBelow f hf A
    intro x₁ x₂ r₁ r₂ a b hx₁ hx₂ ha hb hab
    have hx₁_mem :
        x₁ ∈ {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} := by
      exact ⟨r₁, hx₁⟩
    have hx₂_mem :
        x₂ ∈ {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} := by
      exact ⟨r₂, hx₂⟩
    have hCombo_mem :
        a • x₁ + b • x₂ ∈
          {x : Fin n → ℝ | ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)} := by
      exact (convex_iff_add_mem.1 hFiniteDomainConvex) hx₁_mem hx₂_mem ha hb hab
    -- The domain hypothesis now gives the needed lower bound at the combined target point.
    exact hBddOnFiniteDomain (a • x₁ + b • x₂) hCombo_mem

/-- If every target point already admits some finite epigraph
height for `infPreimage A f`, then each inverse-fiber image of `f` is bounded below. -/
private lemma fiberwise_bddBelow_of_finiteEpigraph {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (A : ConvexProcess m n)
    (hFinite :
      ∀ x : Fin n → ℝ, ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) :
    ∀ x : Fin n → ℝ, BddBelow (f '' A.inverseMap x) := by
  intro x
  rcases hFinite x with ⟨r, hr⟩
  -- Any finite epigraph witness at `x` forces lower boundedness on the corresponding inverse
  -- fiber image.
  exact bddBelow_of_mem_infPreimage_epigraph f A hr

/-- The infimal image of a convex function is convex if every target point admits a
finite epigraph height. -/
lemma convex_infPreimage_of_finiteEpigraph {m n : ℕ}
    (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f) (A : ConvexProcess m n)
    (hFinite :
      ∀ x : Fin n → ℝ, ∃ r : ℝ, (x, r) ∈ WithTopConvexAnalysis.epigraph (infPreimage A f)) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) := by
  -- First convert the everywhere-finite epigraph hypothesis into the fiberwise lower-boundedness
  -- condition needed by the existing conditional convexity theorem.
  have hBdd : ∀ x : Fin n → ℝ, BddBelow (f '' A.inverseMap x) :=
    fiberwise_bddBelow_of_finiteEpigraph f A hFinite
  -- Then invoke the already formalized convexity proof under fiberwise lower boundedness.
  exact convex_infPreimage_of_fiberwise_bddBelow f hf A hBdd

/-- If `f` has a convex real-height epigraph and its values on each inverse fiber of `A`
are bounded below, then the infimal image of `f` under `A` has a convex epigraph. -/
theorem convex_infPreimage_of_bddBelow {m n : ℕ} (f : (Fin m → ℝ) → WithTop ℝ) (hf : WithTopConvexAnalysis.IsConvex f)
    (A : ConvexProcess m n)
    (hBdd : ∀ x : Fin n → ℝ, BddBelow (f '' A.inverseMap x)) :
    WithTopConvexAnalysis.IsConvex (infPreimage A f) := by
  exact convex_infPreimage_of_fiberwise_bddBelow f hf A hBdd

end ConvexProcess
