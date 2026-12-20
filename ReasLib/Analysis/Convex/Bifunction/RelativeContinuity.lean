/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Family
public import ReasLib.Analysis.Convex.Continuous
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.Bifunction.Orientation
public import ReasLib.Analysis.Normed.ClosedBall
import Mathlib.Tactic

/-!
# Continuity on relatively open products

A real-valued function that is concave in its first argument and convex
in its second is jointly continuous on a product of relatively open
convex Euclidean sets. It is Lipschitz on every closed bounded subset
of that product. The proof obtains uniform bounds for the two families
of sections over the compact coordinate projections, then combines
their Lipschitz estimates using the triangle inequality.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 35.
-/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable
open scoped Pointwise

/-- A convex set that is open in the topology induced on its affine span. -/
abbrev IsRelativelyOpenConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) : Prop :=
  Convex ℝ s ∧ IsOpen ((fun x : affineSpan ℝ s => (x : E)) ⁻¹' s)

/-- A real-valued function on `C × D` that is concave in the first variable on `C`
and convex in the second variable on `D`. -/
abbrev IsRealConcaveConvexOn {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (C : Set E) (D : Set F)
    (K : E → F → ℝ) : Prop :=
  (∀ y ∈ D, ConcaveOn ℝ C (fun x => K x y)) ∧ ∀ x ∈ C, ConvexOn ℝ D (K x)

/-- A finite real-valued concave-convex bifunction induces the canonical `EReal`-valued
Section 33 saddle predicate after coercion. -/
theorem IsRealConcaveConvexOn.toEReal
    {m n : ℕ}
    {C : Set (Fin m → ℝ)} {D : Set (Fin n → ℝ)}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    (hK : IsRealConcaveConvexOn C D K) :
    Bifunction.IsConcaveConvexOn C D (fun u v => ((K u v : ℝ) : EReal)) := by
  constructor
  · intro v hv x y hx hy a b ha hb hab hxy
    have hReal :
        a * K x v + b * K y v ≤ K (a • x + b • y) v :=
      (hK.1 v hv).2 hx hy ha hb hab
    simpa only [← EReal.coe_mul, ← EReal.coe_add] using
      EReal.coe_le_coe_iff.mpr hReal
  · intro u hu x y hx hy a b ha hb hab hxy
    have hReal :
        K u (a • x + b • y) ≤ a * K u x + b * K u y :=
      (hK.2 u hu).2 hx hy ha hb hab
    simpa only [← EReal.coe_mul, ← EReal.coe_add] using
      EReal.coe_le_coe_iff.mpr hReal

-- Proof sketch: apply the finite-dimensional facts that convex and concave real-valued
-- functions are locally Lipschitz on relatively open convex domains, separately in each
-- variable, and combine the resulting local estimates on closed bounded subsets.
/-- Helper for Theorem 35.1: a relatively open convex set equals its Euclidean relative
interior. -/
lemma Bifunction.relativeInterior_eq_of_relativelyOpen
    {k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : IsRelativelyOpenConvex s) :
    euclideanRelativeInterior k s = s := by
  -- Rewrite relative openness in the affine-span topology as equality with `intrinsicInterior`.
  have hIntrinsic : intrinsicInterior ℝ s = s := by
    ext x
    constructor
    · intro hx
      exact intrinsicInterior_subset (𝕜 := ℝ) (s := s) hx
    · intro hx
      refine (mem_intrinsicInterior).2 ?_
      let xA : affineSpan ℝ s := ⟨x, subset_affineSpan (k := ℝ) (s := s) hx⟩
      have hxA :
          xA ∈ ((fun y : affineSpan ℝ s => (y : EuclideanSpace ℝ (Fin k))) ⁻¹' s) := by
        simpa [xA] using hx
      have hxInterior :
          xA ∈ interior ((fun y : affineSpan ℝ s => (y : EuclideanSpace ℝ (Fin k))) ⁻¹' s) := by
        exact mem_interior_iff_mem_nhds.2 (hs.2.mem_nhds hxA)
      exact ⟨xA, hxInterior, rfl⟩
  -- Then convert the Euclidean relative interior to `intrinsicInterior`.
  calc
    euclideanRelativeInterior k s = intrinsicInterior ℝ s := by
      exact euclideanRelativeInterior_eq_intrinsicInterior k s
    _ = s := hIntrinsic

/-- Helper for Theorem 35.1: a convex real-valued function on a relatively open convex set is
continuous on that set. -/
lemma Bifunction.continuousOn_relativelyOpen_of_convex
    {k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin k))}
    {f : EuclideanSpace ℝ (Fin k) → ℝ}
    (hs : IsRelativelyOpenConvex s)
    (hf : ConvexOn ℝ s f) :
    ContinuousOn f s := by
  -- The Chapter 2 continuity theorem applies on relative interior, and the bridge lemma
  -- identifies that relative interior with the given relatively open convex set.
  rw [← Bifunction.relativeInterior_eq_of_relativelyOpen (hs := hs)]
  rw [euclideanRelativeInterior_eq_intrinsicInterior]
  exact hf.continuousOn_intrinsicInterior

/-- Helper for Theorem 35.1: every affine coordinate model map between finite-dimensional
Euclidean spaces is globally Lipschitz. -/
lemma Bifunction.exists_lipschitzWith_affineMap
    {k m : ℕ}
    (A : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ∃ L : NNReal, LipschitzWith L A := by
  let Alinear : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.linear.toContinuousLinearMap
  -- Control the affine map by its linear part, since translations cancel in pairwise differences.
  refine ⟨‖Alinear‖₊, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have hLinear :
      ‖Alinear x - Alinear y‖ ≤ (‖Alinear‖₊ : ℝ) * dist x y := by
    simpa [dist_eq_norm] using Alinear.lipschitz.norm_sub_le x y
  have hAffine :
      A x - A y = Alinear (x - y) := by
    simpa [Alinear, sub_eq_add_neg] using (AffineMap.linearMap_vsub A x y).symm
  simpa [dist_eq_norm, hAffine] using hLinear

/-- Helper for Theorem 35.1: an equi-Lipschitz estimate on the coordinate model pulls back along
one Lipschitz parameterization of the original set. -/
lemma Bifunction.equiLipschitz_comp_eqOn
    {α β I : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {S : Set α} {Smodel : Set β}
    {ψ : α → β} {f : I → α → ℝ} {g : I → β → ℝ}
    {L Kψ : NNReal}
    (hSmodel : Smodel = ψ '' S)
    (hψ : LipschitzWith Kψ ψ)
    (hg : ∀ i, LipschitzOnWith L (g i) Smodel)
    (hEq : ∀ i, Set.EqOn (fun x => g i (ψ x)) (f i) S) :
    ∀ i, LipschitzOnWith (L * Kψ) (f i) S := by
  intro i
  have hmaps : Set.MapsTo ψ S Smodel := by
    intro x hx
    rw [hSmodel]
    exact ⟨x, hx, rfl⟩
  have hcomp : LipschitzOnWith (L * Kψ) (g i ∘ ψ) S :=
    (hg i).comp hψ.lipschitzOnWith hmaps
  -- Replace the pulled-back model family with the original family on `S`.
  intro x hx y hy
  simpa [Function.comp, hEq i hx, hEq i hy] using hcomp hx hy

/-- Helper for Theorem 35.1: the relative-open form of Theorem 10.6 gives a uniform Lipschitz
constant on a closed bounded subset. -/
lemma Bifunction.equiLipschitz_on_closed_bounded
    {k : ℕ} {I : Type*}
    {s : Set (EuclideanSpace ℝ (Fin k))}
    {f : I → EuclideanSpace ℝ (Fin k) → ℝ}
    (hs : IsRelativelyOpenConvex s)
    (hf : ∀ i, ConvexOn ℝ s (f i))
    (hpt : Function.PointwiseBoundedOn f s)
    {S : Set (EuclideanSpace ℝ (Fin k))}
    (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S) (hSsub : S ⊆ s) :
    ∃ L : NNReal, ∀ i, LipschitzOnWith L (f i) S := by
  have hrel := Bifunction.relativeInterior_eq_of_relativelyOpen hs
  rw [euclideanRelativeInterior_eq_intrinsicInterior] at hrel
  exact (ConvexOn.family_bounds_of_pointwiseBoundedOn hrel hs.1 f hf hpt hSclosed hSbdd hSsub).2

/-- Helper for Theorem 35.1: every point of a relatively open convex set admits a closed bounded
neighborhood contained in the set. -/
lemma Bifunction.exists_relative_closed_bounded_nhds
    {k : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin k))}
    (hs : IsRelativelyOpenConvex s)
    {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ s) :
    ∃ T : Set (EuclideanSpace ℝ (Fin k)),
      x ∈ T ∧ T ⊆ s ∧ IsClosed T ∧ Bornology.IsBounded T ∧ T ∈ nhdsWithin x s := by
  -- Move `x` into relative interior so the Chapter 2 ball lemma applies.
  have hxri : x ∈ euclideanRelativeInterior k s := by
    rw [Bifunction.relativeInterior_eq_of_relativelyOpen (hs := hs)]
    exact hx
  rcases euclideanRelativeInterior_ball_subset k s hxri with ⟨ε, hεpos, hεsub⟩
  refine
    ⟨Metric.closedBall x (ε / 2) ∩ (affineSpan ℝ s : Set (EuclideanSpace ℝ (Fin k))), ?_, ?_,
      ?_, ?_, ?_⟩
  · -- The center lies in the closed ball and in the affine span.
    constructor
    · simpa [Metric.mem_closedBall, dist_self] using (show (0 : ℝ) ≤ ε / 2 by linarith)
    · exact subset_affineSpan (k := ℝ) (s := s) hx
  · -- The chosen closed ball still stays inside `s` after intersecting the affine span.
    intro y hy
    have hy_ball : y ∈ Metric.closedBall x ε :=
      Metric.closedBall_subset_closedBall (by linarith) hy.1
    have hy_image : y ∈ (fun z => x + z) '' (ε • euclideanUnitBall k) := by
      rw [translate_smul_unitBall_eq_closedBall k x ε hεpos]
      exact hy_ball
    have hy_ri : y ∈ euclideanRelativeInterior k s := hεsub ⟨hy_image, hy.2⟩
    rw [Bifunction.relativeInterior_eq_of_relativelyOpen (hs := hs)] at hy_ri
    exact hy_ri
  · -- Closedness comes from the closed ball and the affine span.
    exact
      Metric.isClosed_closedBall.inter
        (AffineSubspace.closed_of_finiteDimensional (affineSpan ℝ s))
  · -- Boundedness follows because the neighborhood sits inside a closed ball.
    exact
      Bornology.IsBounded.subset (t := Metric.closedBall x (ε / 2)) Metric.isBounded_closedBall
        (by
          intro y hy
          exact hy.1)
  · -- A small ambient ball still lands in the closed ball, and points of `s` already lie in the affine span.
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨ε / 2, by linarith, ?_⟩
    intro y hy
    constructor
    · have hy_dist : dist y x < ε / 2 := by
        simpa [Metric.mem_ball, dist_comm] using hy.1
      simpa [Metric.mem_closedBall, dist_comm] using le_of_lt hy_dist
    · exact subset_affineSpan (k := ℝ) (s := s) hy.2

/-- Helper for Theorem 35.1: a continuous real-valued function has bounded range on a compact
set, written over the corresponding subtype. -/
lemma Bifunction.bounded_range_on_compact
    {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : IsCompact s) {g : α → ℝ} (hg : ContinuousOn g s) :
    Bornology.IsBounded (Set.range fun x : s => g x.1) := by
  -- Rewrite the subtype range as an ordinary image of `s`.
  have hEq : (Set.range fun x : s => g x.1) = g '' s := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  -- Compact images in `ℝ` are bounded.
  simpa [hEq] using (hs.image_of_continuousOn hg).isBounded

/-- Helper for Theorem 35.1: continuity of the slice families over compact projections yields the
pointwise boundedness needed for the one-variable equi-Lipschitz estimates. -/
lemma Bifunction.projectionFamilies_bounded
    {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hXcomp : IsCompact X) (hYcomp : IsCompact Y)
    (hcontX : ∀ y ∈ Y, ContinuousOn (fun x => K x y) X)
    (hcontY : ∀ x ∈ X, ContinuousOn (K x) Y) :
    (∀ y ∈ Y, Bornology.IsBounded (Set.range fun x : X => K x.1 y)) ∧
      (∀ x ∈ X, Bornology.IsBounded (Set.range fun y : Y => K x y.1)) := by
  constructor
  · intro y hy
    -- Fixing `y`, compactness of `X` bounds the corresponding first-variable slice.
    exact
      Bifunction.bounded_range_on_compact
        (hs := hXcomp) (hg := hcontX y hy)
  · intro x hx
    -- Fixing `x`, compactness of `Y` bounds the corresponding second-variable slice.
    exact
      Bifunction.bounded_range_on_compact
        (hs := hYcomp) (hg := hcontY x hx)

/-- Helper for Theorem 35.1: coordinatewise Lipschitz estimates assemble into a product
Lipschitz estimate on `X × Y`. -/
lemma Bifunction.lipschitzOn_product_of_slices
    {m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin m))} {Y : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {Lx Ly : NNReal}
    (hX : ∀ y ∈ Y, LipschitzOnWith Lx (fun x => K x y) X)
    (hY : ∀ x ∈ X, LipschitzOnWith Ly (K x) Y) :
    LipschitzOnWith (Lx + Ly) (Function.uncurry K) (X ×ˢ Y) := by
  -- Compare `(x,y)` to `(x',y')` by changing one coordinate at a time.
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro p hp q hq
  rcases hp with ⟨hpX, hpY⟩
  rcases hq with ⟨hqX, hqY⟩
  have hx :
      dist (K p.1 p.2) (K q.1 p.2) ≤ (Lx : ℝ) * dist p.1 q.1 :=
    (hX p.2 hpY).dist_le_mul p.1 hpX q.1 hqX
  have hy :
      dist (K q.1 p.2) (K q.1 q.2) ≤ (Ly : ℝ) * dist p.2 q.2 :=
    (hY q.1 hqX).dist_le_mul p.2 hpY q.2 hqY
  have hx' : (Lx : ℝ) * dist p.1 q.1 ≤ (Lx : ℝ) * dist p q := by
    gcongr
    simpa [Prod.dist_eq] using (le_max_left (dist p.1 q.1) (dist p.2 q.2))
  have hy' : (Ly : ℝ) * dist p.2 q.2 ≤ (Ly : ℝ) * dist p q := by
    gcongr
    simpa [Prod.dist_eq] using (le_max_right (dist p.1 q.1) (dist p.2 q.2))
  calc
    dist (Function.uncurry K p) (Function.uncurry K q)
        ≤ dist (K p.1 p.2) (K q.1 p.2) + dist (K q.1 p.2) (K q.1 q.2) := by
          simpa [Function.uncurry] using dist_triangle (K p.1 p.2) (K q.1 p.2) (K q.1 q.2)
    _ ≤ (Lx : ℝ) * dist p.1 q.1 + (Ly : ℝ) * dist p.2 q.2 := add_le_add hx hy
    _ ≤ (Lx : ℝ) * dist p q + (Ly : ℝ) * dist p q := add_le_add hx' hy'
    _ = ((Lx + Ly : NNReal) : ℝ) * dist p q := by
      rw [← add_mul]
      norm_num

/-- Theorem 35.1: if `C ⊆ ℝ^m` and `D ⊆ ℝ^n` are relatively open convex sets and
`K` is a finite concave-convex function on `C × D`, then `K` is continuous relative to
`C × D`; in fact, on every closed bounded subset of `C × D`, `K` is Lipschitzian. -/
theorem Bifunction.continuousOn_and_lipschitzOn_of_concaveConvex
    {m n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))} {D : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : IsRelativelyOpenConvex C) (hD : IsRelativelyOpenConvex D)
    (hK : IsRealConcaveConvexOn C D K) :
    ContinuousOn (Function.uncurry K) (C ×ˢ D) ∧
      ∀ S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
        S ⊆ C ×ˢ D → IsClosed S → Bornology.IsBounded S →
          ∃ L : NNReal, LipschitzOnWith L (Function.uncurry K) S := by
  classical
  -- First establish the closed-bounded Lipschitz estimate, since the continuity argument will
  -- use it on product neighborhoods.
  have hLipClosedBounded :
      ∀ S : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)),
        S ⊆ C ×ˢ D → IsClosed S → Bornology.IsBounded S →
          ∃ L : NNReal, LipschitzOnWith L (Function.uncurry K) S := by
    intro S hSsub hSclosed hSbdd
    set X : Set (EuclideanSpace ℝ (Fin m)) := Prod.fst '' S
    set Y : Set (EuclideanSpace ℝ (Fin n)) := Prod.snd '' S
    -- Closed bounded subsets of the product are compact, so their projections are compact too.
    have hScomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hSclosed hSbdd
    have hXcomp : IsCompact X := by
      simpa [X] using hScomp.image continuous_fst
    have hYcomp : IsCompact Y := by
      simpa [Y] using hScomp.image continuous_snd
    have hXsub : X ⊆ C := by
      intro x hx
      rcases hx with ⟨p, hpS, rfl⟩
      exact (hSsub hpS).1
    have hYsub : Y ⊆ D := by
      intro y hy
      rcases hy with ⟨p, hpS, rfl⟩
      exact (hSsub hpS).2
    have hXclosed : IsClosed X := hXcomp.isClosed
    have hYclosed : IsClosed Y := hYcomp.isClosed
    have hXbdd : Bornology.IsBounded X := hXcomp.isBounded
    have hYbdd : Bornology.IsBounded Y := hYcomp.isBounded
    -- Route correction: the first-variable slices are concave, so we pass to their negatives to
    -- match the convex family theorem and then convert the Lipschitz estimate back.
    let firstFamily : Y → EuclideanSpace ℝ (Fin m) → ℝ := fun y x => -K x y.1
    let secondFamily : X → EuclideanSpace ℝ (Fin n) → ℝ := fun x y => K x.1 y
    have hFirstConv : ∀ y, ConvexOn ℝ C (firstFamily y) := by
      intro y
      exact neg_convexOn_iff.mpr (hK.1 y.1 (hYsub y.2))
    have hSecondConv : ∀ x, ConvexOn ℝ D (secondFamily x) := by
      intro x
      simpa [secondFamily] using hK.2 x.1 (hXsub x.2)
    have hFirstPointwise : Function.PointwiseBoundedOn firstFamily C := by
      intro x hxC
      have hcontSlice :
          ContinuousOn (fun y => K x y) D :=
        Bifunction.continuousOn_relativelyOpen_of_convex
          (hs := hD) (hf := hK.2 x hxC)
      have hcontY : ContinuousOn (fun y => K x y) Y := hcontSlice.mono hYsub
      have hbdd :
          Bornology.IsBounded (Set.range fun y : Y => K x y.1) :=
        Bifunction.bounded_range_on_compact
          (hs := hYcomp) (hg := hcontY)
      have hEq :
          (Set.range fun y : Y => -K x y.1) =
            Neg.neg '' (Set.range fun y : Y => K x y.1) := by
        ext z
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨K x y.1, ⟨y, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨y, rfl⟩, rfl⟩
          exact ⟨y, rfl⟩
      simpa [firstFamily, hEq] using hbdd.neg
    have hSecondPointwise : Function.PointwiseBoundedOn secondFamily D := by
      intro y hyD
      have hconcSlice : ConcaveOn ℝ C (fun x => K x y) := hK.1 y hyD
      have hconvNeg : ConvexOn ℝ C (fun x => -K x y) := neg_convexOn_iff.mpr hconcSlice
      have hcontNeg :
          ContinuousOn (fun x => -K x y) C :=
        Bifunction.continuousOn_relativelyOpen_of_convex
          (hs := hC) (hf := hconvNeg)
      have hcontX : ContinuousOn (fun x => K x y) X := by
        have hEq : (fun x => - -K x y) = (fun x => K x y) := funext fun x => neg_neg _
        rw [← hEq]
        exact hcontNeg.neg.mono hXsub
      exact
        Bifunction.bounded_range_on_compact
          (hs := hXcomp) (hg := hcontX)
    have hFirstLip :
        ∃ L : NNReal, ∀ y, LipschitzOnWith L (firstFamily y) X :=
      Bifunction.equiLipschitz_on_closed_bounded
        (hs := hC) (hf := hFirstConv) (hpt := hFirstPointwise)
        (hSclosed := hXclosed) (hSbdd := hXbdd) (hSsub := hXsub)
    have hSecondLip :
        ∃ L : NNReal, ∀ x, LipschitzOnWith L (secondFamily x) Y :=
      Bifunction.equiLipschitz_on_closed_bounded
        (hs := hD) (hf := hSecondConv) (hpt := hSecondPointwise)
        (hSclosed := hYclosed) (hSbdd := hYbdd) (hSsub := hYsub)
    rcases hFirstLip with ⟨Lx, hLx⟩
    rcases hSecondLip with ⟨Ly, hLy⟩
    have hFirstLipOriginal :
        ∀ y ∈ Y, LipschitzOnWith Lx (fun x => K x y) X := by
      intro y hy
      refine LipschitzOnWith.of_dist_le_mul ?_
      intro x hx x' hx'
      simpa [firstFamily] using (hLx ⟨y, hy⟩).dist_le_mul x hx x' hx'
    have hSecondLipOriginal :
        ∀ x ∈ X, LipschitzOnWith Ly (fun y => K x y) Y := by
      intro x hx
      simpa [secondFamily] using hLy ⟨x, hx⟩
    have hProdLip :
        LipschitzOnWith (Lx + Ly) (Function.uncurry K) (X ×ˢ Y) :=
      Bifunction.lipschitzOn_product_of_slices
        (hX := hFirstLipOriginal) (hY := hSecondLipOriginal)
    have hSXY : S ⊆ X ×ˢ Y := by
      intro p hpS
      refine ⟨?_, ?_⟩
      · exact ⟨p, hpS, rfl⟩
      · exact ⟨p, hpS, rfl⟩
    exact ⟨Lx + Ly, hProdLip.mono hSXY⟩
  refine ⟨?_, hLipClosedBounded⟩
  intro p hp
  rcases p with ⟨x, y⟩
  -- Build closed bounded neighborhoods in each factor and apply the Lipschitz estimate there.
  rcases
      Bifunction.exists_relative_closed_bounded_nhds
        (hs := hC) hp.1 with
    ⟨TC, hxTC, hTCsub, hTCclosed, hTCbdd, hTCnhds⟩
  rcases
      Bifunction.exists_relative_closed_bounded_nhds
        (hs := hD) hp.2 with
    ⟨TD, hyTD, hTDsub, hTDclosed, hTDbdd, hTDnhds⟩
  have hProdSub : TC ×ˢ TD ⊆ C ×ˢ D := by
    intro q hq
    exact ⟨hTCsub hq.1, hTDsub hq.2⟩
  have hProdClosed : IsClosed (TC ×ˢ TD) := hTCclosed.prod hTDclosed
  have hProdBdd : Bornology.IsBounded (TC ×ˢ TD) := hTCbdd.prod hTDbdd
  rcases hLipClosedBounded (TC ×ˢ TD) hProdSub hProdClosed hProdBdd with ⟨L, hL⟩
  have hContProd : ContinuousOn (Function.uncurry K) (TC ×ˢ TD) := hL.continuousOn
  have hpProd : (x, y) ∈ TC ×ˢ TD := ⟨hxTC, hyTD⟩
  have hProdNhds : TC ×ˢ TD ∈ nhdsWithin (x, y) (C ×ˢ D) := by
    simpa [nhdsWithin_prod_eq] using Filter.prod_mem_prod hTCnhds hTDnhds
  -- Continuity on a neighborhood within `C × D` upgrades to continuity relative to `C × D`.
  exact (hContProd (x, y) hpProd).mono_left (nhdsWithin_le_of_mem hProdNhds)

-- Proof sketch: repeat the coordinate-model reduction from the Theorem 35.1 helper, but now
-- transport the subset witness through the affine chart and apply the subset-witness form of
-- Theorem 10.6 on the open model domain.
/-- Helper for Theorem 35.2: the subset-witness form of Theorem 10.6 extends from open convex
domains to relatively open convex domains. -/
lemma Bifunction.family_bounds_on_relativelyOpen
    {k : ℕ} {I : Type*}
    {s : Set (EuclideanSpace ℝ (Fin k))}
    {f : I → EuclideanSpace ℝ (Fin k) → ℝ}
    (hs : IsRelativelyOpenConvex s)
    (hf : ∀ i, ConvexOn ℝ s (f i))
    {s' : Set (EuclideanSpace ℝ (Fin k))} (hs'sub : s' ⊆ s)
    (hs'hull : s ⊆ convexHull ℝ (closure s'))
    (hs'bdAbove : ∀ x ∈ s', BddAbove (Set.range fun i : I => f i x))
    (hexists_bddBelow : ∃ x ∈ s, BddBelow (Set.range fun i : I => f i x))
    {S : Set (EuclideanSpace ℝ (Fin k))}
    (hSclosed : IsClosed S) (hSbdd : Bornology.IsBounded S) (hSsub : S ⊆ s) :
    Function.UniformlyBoundedOn f S ∧ Function.EquiLipschitzRelativeTo f S := by
  have hrel := Bifunction.relativeInterior_eq_of_relativelyOpen hs
  rw [euclideanRelativeInterior_eq_intrinsicInterior] at hrel
  exact ConvexOn.family_bounds_of_bddOnSubset hrel hs.1 f hf hs'sub hs'hull hs'bdAbove
    hexists_bddBelow hSclosed hSbdd hSsub
