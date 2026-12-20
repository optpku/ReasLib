/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.PositiveSpan
import ReasLib.Analysis.Convex.FiniteCombination
import Mathlib.Analysis.Convex.Combination
public import ReasLib.Analysis.Convex.RecessionCone.Basic

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

/-! # Mixed convex hulls -/

public section

open scoped BigOperators Pointwise

/-- The mixed convex hull is the least convex set containing `S₀` and closed under translations
`x ↦ x + t • d` for every direction `d ∈ S₁` and every `t ≥ 0`. -/
@[expose] def mixedConvexHull {n : Nat} (S₀ S₁ : Set (Fin n → Real)) : Set (Fin n → Real) :=
  ⋂₀ {C : Set (Fin n → Real) |
    Convex ℝ C ∧ S₀ ⊆ C ∧ ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : Real, 0 ≤ t → x + t • d ∈ C}

/-- The mixed convex hull is convex. -/
lemma convex_mixedConvexHull {n : Nat} (S₀ S₁ : Set (Fin n → Real)) :
    Convex ℝ (mixedConvexHull (n := n) S₀ S₁) := by
  classical
  unfold mixedConvexHull
  refine convex_sInter ?_
  intro C hC
  have hC' :
      Convex ℝ C ∧ S₀ ⊆ C ∧
        ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : Real, 0 ≤ t → x + t • d ∈ C := by
    simpa using hC
  exact hC'.1

/-- Elements of `S₀ + ray S₁` lie in the mixed convex hull. -/
lemma add_ray_subset_mixedConvexHull {n : Nat} (S₀ S₁ : Set (Fin n → Real)) :
    S₀ + ray n S₁ ⊆ mixedConvexHull (n := n) S₀ S₁ := by
  intro x hx
  rcases (Set.mem_add).1 hx with ⟨a, haS₀, r, hr, rfl⟩
  refine (Set.mem_sInter).2 ?_
  intro C hC
  rcases (by simpa using hC) with ⟨_hconv, hS₀C, hrec⟩
  rcases ray_mem_decompose hr with rfl | ⟨d, hd, t, ht, rfl⟩
  · simpa using hS₀C haS₀
  · exact hrec hd (hS₀C haS₀) t ht

/-- The sum of the convex hull of the points and the cone of the directions is convex,
contains the points, and is stable under nonnegative translations along the directions. -/
private lemma convexHull_add_cone_admissible {n : Nat} (S₀ S₁ : Set (Fin n → Real)) :
    Convex ℝ (convexHull ℝ S₀ + cone n S₁) ∧
      S₀ ⊆ convexHull ℝ S₀ + cone n S₁ ∧
      ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ convexHull ℝ S₀ + cone n S₁ → ∀ t : Real, 0 ≤ t →
        x + t • d ∈ convexHull ℝ S₀ + cone n S₁ := by
  rw [cone_eq_pointedConeHull]
  refine ⟨(convex_convexHull ℝ S₀).add (PointedCone.hull ℝ S₁).convex, ?_, ?_⟩
  · intro x hx
    simpa using Set.add_mem_add (subset_convexHull ℝ S₀ hx) (PointedCone.hull ℝ S₁).zero_mem
  · intro d hd x hx t ht
    rcases Set.mem_add.mp hx with ⟨x₀, hx₀, u, hu, rfl⟩
    have htd := (PointedCone.hull ℝ S₁).smul_mem ht (PointedCone.subset_hull hd)
    simpa only [add_assoc] using Set.add_mem_add hx₀ ((PointedCone.hull ℝ S₁).add_mem hu htd)

/-- The mixed convex hull is the convex hull of the sum of the points and the ray set.
This is also the sum of the convex hull of the points and the convex cone of the directions. -/
theorem mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone {n : Nat} (S₀ S₁ : Set (Fin n → Real)) :
    mixedConvexHull S₀ S₁ = convexHull ℝ (S₀ + ray n S₁) ∧
      convexHull ℝ (S₀ + ray n S₁) = convexHull ℝ S₀ + cone n S₁ := by
  classical
  have hconv_add : convexHull ℝ (S₀ + ray n S₁) = convexHull ℝ S₀ + cone n S₁ := by
    simpa [cone] using
      (convexHull_add (R := Real) (s := S₀) (t := ray n S₁))
  have hsubset1 : convexHull ℝ (S₀ + ray n S₁) ⊆ mixedConvexHull S₀ S₁ := by
    refine convexHull_min ?_ (convex_mixedConvexHull (n := n) S₀ S₁)
    exact add_ray_subset_mixedConvexHull (n := n) S₀ S₁
  have hCstar_mem :
      (convexHull ℝ S₀ + cone n S₁) ∈
        {C : Set (Fin n → Real) |
          Convex ℝ C ∧ S₀ ⊆ C ∧
            ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : Real, 0 ≤ t → x + t • d ∈ C} := by
    simpa using (convexHull_add_cone_admissible (n := n) S₀ S₁)
  have hsubset2 : mixedConvexHull S₀ S₁ ⊆ convexHull ℝ (S₀ + ray n S₁) := by
    have hsubset2' : mixedConvexHull S₀ S₁ ⊆ convexHull ℝ S₀ + cone n S₁ := by
      simpa [mixedConvexHull] using (Set.sInter_subset_of_mem hCstar_mem)
    simpa [hconv_add] using hsubset2'
  refine ⟨subset_antisymm hsubset2 hsubset1, hconv_add⟩

/-- The mixed convex hull is the Minkowski sum of the convex hull of the points and the
carrier of the pointed cone hull of the directions. -/
theorem mixedConvexHull_eq_convexHull_add_pointedConeHull {n : Nat}
    (S₀ S₁ : Set (Fin n → ℝ)) :
    mixedConvexHull S₀ S₁ = convexHull ℝ S₀ + (PointedCone.hull ℝ S₁ : Set (Fin n → ℝ)) := by
  obtain ⟨h₁, h₂⟩ := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone S₀ S₁
  rw [h₁, h₂, cone_eq_pointedConeHull]

/-- A linear map sends a mixed convex hull to the mixed convex hull of the images of its
point and direction sets. -/
theorem LinearMap.image_mixedConvexHull {n m : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (S₀ S₁ : Set (Fin n → ℝ)) :
    L '' mixedConvexHull S₀ S₁ = mixedConvexHull (L '' S₀) (L '' S₁) := by
  have hcone :
      L '' (PointedCone.hull ℝ S₁ : Set (Fin n → ℝ)) =
        (PointedCone.hull ℝ (L '' S₁) : Set (Fin m → ℝ)) := by
    let restrictedMap := L.restrictScalars {r : ℝ // 0 ≤ r}
    change restrictedMap '' (Submodule.span {r : ℝ // 0 ≤ r} S₁ : Set (Fin n → ℝ)) =
      (Submodule.span {r : ℝ // 0 ≤ r} (restrictedMap '' S₁) : Set (Fin m → ℝ))
    rw [Submodule.span_image, Submodule.map_coe]
  rw [mixedConvexHull_eq_convexHull_add_pointedConeHull,
    mixedConvexHull_eq_convexHull_add_pointedConeHull (L '' S₀) (L '' S₁),
    Set.image_add L, L.image_convexHull, hcone]

/-- A mixed convex combination of `m` terms has a block of `1 ≤ k ≤ m` points from `S₀`
and a block of `m - k` vectors from the origin-adjoined ray set of `S₁`. All coefficients
are nonnegative, and the point coefficients sum to one. -/
@[expose] def IsMixedConvexCombination (n m : Nat) (S₀ S₁ : Set (Fin n → Real)) (x : Fin n → Real) : Prop :=
  ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧
    ∃ (p : Fin k → Fin n → Real) (d : Fin (m - k) → Fin n → Real)
      (a : Fin k → Real) (b : Fin (m - k) → Real),
      (∀ i, p i ∈ S₀) ∧ (∀ j, d j ∈ ray n S₁) ∧
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧
      (∑ i, a i = (1 : Real)) ∧ x = (∑ i, a i • p i) + (∑ j, b j • d j)

/-- Membership in the mixed convex hull gives a mixed convex combination. -/
private lemma exists_mixedConvexCombination_of_mem_mixedConvexHull {n : Nat}
    {S₀ S₁ : Set (Fin n → Real)} {x : Fin n → Real} :
    x ∈ mixedConvexHull S₀ S₁ → ∃ m : Nat, IsMixedConvexCombination n m S₀ S₁ x := by
  intro hx
  obtain ⟨h₁, h₂⟩ := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone S₀ S₁
  rw [h₁, h₂] at hx
  rcases Set.mem_add.mp hx with ⟨x₀, hx₀, u, hu, rfl⟩
  obtain ⟨k, p, a, hp, ha, ha_sum, hpoint⟩ :=
    ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin.mp hx₀
  obtain ⟨l, d, b, hd, hb, _, hdir⟩ :=
    ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin.mp (show u ∈ convexHull ℝ (ray n S₁) from hu)
  have hk : 1 ≤ k := by
    cases k with
    | zero => simp at ha_sum
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  let e : Fin (k + l - k) ≃ Fin l := Equiv.cast (congrArg Fin (by simp : k + l - k = l))
  refine ⟨k + l, k, hk, Nat.le_add_right k l, p, d ∘ e, a, b ∘ e, hp,
    fun j => hd (e j), ha, fun j => hb (e j), ha_sum, ?_⟩
  rw [hpoint, ← hdir]
  congr 1
  exact (Equiv.sum_comp e (fun j => b j • d j)).symm

/-- A mixed convex combination lies in the mixed convex hull. -/
lemma mem_mixedConvexHull_of_IsMixedConvexCombination {n m : Nat}
    {S₀ S₁ : Set (Fin n → Real)} {x : Fin n → Real} :
    IsMixedConvexCombination n m S₀ S₁ x → x ∈ mixedConvexHull S₀ S₁ := by
  rintro ⟨k, _, _, p, d, a, b, hp, hd, ha, hb, ha_sum, rfl⟩
  obtain ⟨h₁, h₂⟩ := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone S₀ S₁
  rw [h₁, h₂]
  exact Set.add_mem_add
    (ReasLib.Analysis.Convex.mem_convexHull_iff_exists_fin.mpr ⟨k, p, a, hp, ha, ha_sum, rfl⟩)
    (sum_smul_mem_cone_of_nonneg_mem_ray d b hd hb)

/-- A vector lies in the mixed convex hull exactly when it is a finite mixed convex combination
of the points and rays. -/
theorem mem_mixedConvexHull_iff_exists_mixedConvexCombination {n : Nat}
    (S₀ S₁ : Set (Fin n → Real)) (x : Fin n → Real) :
    x ∈ mixedConvexHull S₀ S₁ ↔ ∃ m : Nat, IsMixedConvexCombination n m S₀ S₁ x := by
  constructor
  · intro hx
    exact exists_mixedConvexCombination_of_mem_mixedConvexHull (n := n) (S₀ := S₀) (S₁ := S₁)
      (x := x) hx
  · rintro ⟨m, hx⟩
    exact mem_mixedConvexHull_of_IsMixedConvexCombination (n := n) (m := m)
      (S₀ := S₀) (S₁ := S₁) (x := x) hx

/-- Extract a strict mixed convex combination from membership in a mixed convex hull. -/
lemma exists_strict_mixedConvexCombination_of_mem_mixedConvexHull {n : ℕ}
    {S₀ S₁ : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ mixedConvexHull (n := n) S₀ S₁) :
    ∃ k m : ℕ, ∃ p : Fin k → Fin n → ℝ, ∃ d : Fin m → Fin n → ℝ,
      ∃ a : Fin k → ℝ, ∃ b : Fin m → ℝ,
        (∀ i, p i ∈ S₀) ∧ (∀ j, d j ∈ S₁) ∧
        (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
        (∑ i, a i = 1) ∧ x = (∑ i, a i • p i) + (∑ j, b j • d j) := by
  classical
  obtain ⟨m, hmix⟩ := (mem_mixedConvexHull_iff_exists_mixedConvexCombination S₀ S₁ x).1 hx
  rcases hmix with ⟨k, _hkpos, _hkle, p, d, a, b, hp, hd, ha, hb, hasum, hxeq⟩
  -- Drop zero coefficients in the point part.
  let I : Type := {i : Fin k // a i ≠ 0}
  let k' : ℕ := Fintype.card I
  let e : I ≃ Fin k' := Fintype.equivFin I
  let p' : Fin k' → Fin n → ℝ := fun i => p (e.symm i).1
  let a' : Fin k' → ℝ := fun i => a (e.symm i).1
  have hp' : ∀ i, p' i ∈ S₀ := by
    intro i
    simpa [p'] using hp (e.symm i).1
  have ha'pos : ∀ i, 0 < a' i := by
    intro i
    have hne : a (e.symm i).1 ≠ 0 := (e.symm i).property
    have hnonneg : 0 ≤ a (e.symm i).1 := ha (e.symm i).1
    have hne' : (0 : ℝ) ≠ a (e.symm i).1 := by
      simpa [eq_comm] using hne
    exact lt_of_le_of_ne hnonneg hne'
  have hsum_points_filter :
      (∑ i, a i • p i) =
        ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • p i := by
    have hsum_if :
        (∑ i, a i • p i) = ∑ i, (if a i ≠ 0 then a i • p i else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : a i = 0 <;> simp [h]
    have hsum_filter' :
        ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • p i =
          ∑ i, (if a i ≠ 0 then a i • p i else 0) := by
      simpa using
        (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
          (f := fun i => a i • p i) (p := fun i => a i ≠ 0))
    calc
      (∑ i, a i • p i) = ∑ i, (if a i ≠ 0 then a i • p i else 0) := hsum_if
      _ =
          ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • p i := by
            symm
            exact hsum_filter'
  have hsum_points_subtype :
      ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • p i =
        ∑ i : I, a i.1 • p i.1 := by
    refine (Finset.sum_subtype (s := Finset.univ.filter (fun i => a i ≠ 0))
      (p := fun i => a i ≠ 0) (f := fun i => a i • p i) ?_)
    intro i
    simp
  have hsum_points_equiv :
      ∑ i, a' i • p' i = ∑ i : I, a i.1 • p i.1 := by
    simpa [a', p'] using
      (Equiv.sum_comp (e.symm) (fun i : I => a i.1 • p i.1))
  have hsum_points :
      ∑ i, a' i • p' i = ∑ i, a i • p i := by
    calc
      ∑ i, a' i • p' i = ∑ i : I, a i.1 • p i.1 := hsum_points_equiv
      _ = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i • p i := by
          symm
          exact hsum_points_subtype
      _ = ∑ i, a i • p i := by
          symm
          exact hsum_points_filter
  have hsum_a_filter :
      (∑ i, a i) = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i := by
    have hsum_if : (∑ i, a i) = ∑ i, (if a i ≠ 0 then a i else 0) := by
      refine Finset.sum_congr rfl ?_
      intro i _hi
      by_cases h : a i = 0 <;> simp [h]
    have hsum_filter' :
        ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i =
          ∑ i, (if a i ≠ 0 then a i else 0) := by
      simpa using
        (Finset.sum_filter (s := (Finset.univ : Finset (Fin k)))
          (f := fun i => a i) (p := fun i => a i ≠ 0))
    calc
      (∑ i, a i) = ∑ i, (if a i ≠ 0 then a i else 0) := hsum_if
      _ = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i := by
          symm
          exact hsum_filter'
  have hsum_a_subtype :
      ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i = ∑ i : I, a i.1 := by
    refine (Finset.sum_subtype (s := Finset.univ.filter (fun i => a i ≠ 0))
      (p := fun i => a i ≠ 0) (f := fun i => a i) ?_)
    intro i
    simp
  have hsum_a_equiv : ∑ i, a' i = ∑ i : I, a i.1 := by
    simpa [a'] using (Equiv.sum_comp (e.symm) (fun i : I => a i.1))
  have hsum_a : ∑ i, a' i = 1 := by
    calc
      ∑ i, a' i = ∑ i : I, a i.1 := hsum_a_equiv
      _ = ∑ i ∈ Finset.univ.filter (fun i => a i ≠ 0), a i := by
          symm
          exact hsum_a_subtype
      _ = ∑ i, a i := by
          symm
          exact hsum_a_filter
      _ = 1 := hasum
  -- Convert ray directions into genuine directions in `S₁`.
  let J : Type := {j : Fin (m - k) // b j ≠ 0 ∧ d j ≠ 0}
  have hdir :
      ∀ j : J, ∃ s ∈ S₁, ∃ t : ℝ, 0 < t ∧ d j.1 = t • s := by
    intro j
    have hdj : d j.1 ∈ ray n S₁ := hd j.1
    have hdj_ne : d j.1 ≠ 0 := j.2.2
    have hdj' : d j.1 ∈ rayNonneg n S₁ := by
      rcases (Set.mem_insert_iff).1 hdj with hzero | hray
      · exact (hdj_ne hzero).elim
      · exact hray
    rcases hdj' with ⟨s, hs, t, ht, hdt⟩
    have htpos : 0 < t := by
      have hne : t ≠ 0 := by
        intro ht0
        apply hdj_ne
        calc
          d j.1 = t • s := hdt
          _ = 0 := by simp [ht0]
      exact lt_of_le_of_ne ht (by symm; exact hne)
    exact ⟨s, hs, t, htpos, hdt⟩
  classical
  choose s hs t htpos hdt using hdir
  let m' : ℕ := Fintype.card J
  let e2 : J ≃ Fin m' := Fintype.equivFin J
  let d' : Fin m' → Fin n → ℝ := fun j => s (e2.symm j)
  let b' : Fin m' → ℝ := fun j => b (e2.symm j).1 * t (e2.symm j)
  have hd' : ∀ j, d' j ∈ S₁ := by
    intro j
    simpa [d'] using hs (e2.symm j)
  have hb'pos : ∀ j, 0 < b' j := by
    intro j
    have hbne : b (e2.symm j).1 ≠ 0 := (e2.symm j).property.1
    have hbnonneg : 0 ≤ b (e2.symm j).1 := hb (e2.symm j).1
    have hbpos : 0 < b (e2.symm j).1 := by
      have hbne' : (0 : ℝ) ≠ b (e2.symm j).1 := by
        simpa [eq_comm] using hbne
      exact lt_of_le_of_ne hbnonneg hbne'
    exact mul_pos hbpos (htpos (e2.symm j))
  have hsum_dir_filter :
      (∑ j, b j • d j) =
        ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0), b j • d j := by
    have hsum_if :
        (∑ j, b j • d j) =
          ∑ j, (if b j ≠ 0 ∧ d j ≠ 0 then b j • d j else 0) := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      by_cases hb0 : b j = 0
      · simp [hb0]
      by_cases hd0 : d j = 0
      · simp [hb0, hd0]
      · simp [hb0, hd0]
    have hsum_filter' :
        ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0), b j • d j =
          ∑ j, (if b j ≠ 0 ∧ d j ≠ 0 then b j • d j else 0) := by
      simpa using
        (Finset.sum_filter (s := (Finset.univ : Finset (Fin (m - k))))
          (f := fun j => b j • d j) (p := fun j => b j ≠ 0 ∧ d j ≠ 0))
    calc
      (∑ j, b j • d j) =
          ∑ j, (if b j ≠ 0 ∧ d j ≠ 0 then b j • d j else 0) := hsum_if
      _ =
          ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0), b j • d j := by
            symm
            exact hsum_filter'
  have hsum_dir_subtype :
      ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0), b j • d j =
        ∑ j : J, b j.1 • d j.1 := by
    refine (Finset.sum_subtype (s := Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0))
      (p := fun j => b j ≠ 0 ∧ d j ≠ 0) (f := fun j => b j • d j) ?_)
    intro j
    simp
  have hsum_dir_rewrite :
      ∑ j : J, b j.1 • d j.1 = ∑ j : J, (b j.1 * t j) • s j := by
    refine Finset.sum_congr rfl ?_
    intro j _hj
    have hdt' : d j.1 = t j • s j := hdt j
    simp [hdt', smul_smul]
  have hsum_dir_equiv :
      ∑ j, b' j • d' j = ∑ j : J, (b j.1 * t j) • s j := by
    simpa [b', d'] using
      (Equiv.sum_comp (e2.symm) (fun j : J => (b j.1 * t j) • s j))
  have hsum_dir :
      ∑ j, b' j • d' j = ∑ j, b j • d j := by
    calc
      ∑ j, b' j • d' j = ∑ j : J, (b j.1 * t j) • s j := hsum_dir_equiv
      _ = ∑ j : J, b j.1 • d j.1 := by
          symm
          exact hsum_dir_rewrite
      _ = ∑ j ∈ Finset.univ.filter (fun j => b j ≠ 0 ∧ d j ≠ 0), b j • d j := by
          symm
          exact hsum_dir_subtype
      _ = ∑ j, b j • d j := by
          symm
          exact hsum_dir_filter
  have hxeq' :
      x = (∑ i, a' i • p' i) + (∑ j, b' j • d' j) := by
    calc
      x = (∑ i, a i • p i) + (∑ j, b j • d j) := hxeq
      _ = (∑ i, a' i • p' i) + (∑ j, b' j • d' j) := by
          simp [hsum_points.symm, hsum_dir.symm]
  refine ⟨k', m', p', d', a', b', ?_, ?_, ?_, ?_, ?_, hxeq'⟩
  · exact hp'
  · exact hd'
  · exact ha'pos
  · exact hb'pos
  · exact hsum_a

/-- A mixed convex combination over fixed finite families lies in their mixed convex hull. -/
lemma mem_mixedConvexHull_range_of_exists_coeffs {n k m : ℕ}
    (p : Fin k → Fin n → ℝ) (d : Fin m → Fin n → ℝ) {y : Fin n → ℝ}
    (a : Fin k → ℝ) (b : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hsum : ∑ i, a i = 1)
    (hy : y = (∑ i, a i • p i) + (∑ j, b j • d j)) :
    y ∈ mixedConvexHull (n := n) (Set.range p) (Set.range d) := by
  classical
  have hkpos : 0 < k := by
    by_contra hkpos
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hkpos)
    subst hk0
    simp at hsum
  have hk : 1 ≤ k := Nat.succ_le_iff.2 hkpos
  have hk_le : k ≤ k + m := Nat.le_add_right k m
  have hkm : k + m - k = m := Nat.add_sub_cancel_left k m
  refine
    mem_mixedConvexHull_of_IsMixedConvexCombination (n := n) (m := k + m)
      (S₀ := Set.range p) (S₁ := Set.range d) ?_
  let d' : Fin (k + m - k) → Fin n → ℝ := fun j => d (Fin.cast hkm j)
  let b' : Fin (k + m - k) → ℝ := fun j => b (Fin.cast hkm j)
  refine ⟨k, hk, hk_le, p, d', a, b', ?_, ?_, ha, ?_, hsum, ?_⟩
  · intro i
    exact ⟨i, rfl⟩
  · intro j
    exact mem_ray_of_mem (Set.mem_range_self (Fin.cast hkm j))
  ·
    intro j
    simpa [b'] using hb (Fin.cast hkm j)
  ·
    have hsum_bd : (∑ j, b' j • d' j) = ∑ j, b j • d j := by
      simpa [b', d'] using (Equiv.sum_comp (finCongr hkm) (fun j => b j • d j))
    calc
      y = (∑ i, a i • p i) + (∑ j, b j • d j) := hy
      _ = (∑ i, a i • p i) + (∑ j, b' j • d' j) := by simp [hsum_bd]

/-- Mixed convex hull with point-set `{0}` agrees with the cone. -/
lemma mixedConvexHull_singleton_zero_eq_cone {n : Nat} (T : Set (Fin n → Real)) :
    mixedConvexHull ({0} : Set (Fin n → Real)) T = cone n T := by
  have hrepr := mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) ({0} : Set
    (Fin n → Real)) T
  have hzero : ({0} : Set (Fin n → Real)) + ray n T = ray n T := by
    ext x
    constructor
    · intro hx
      rcases (Set.mem_add).1 hx with ⟨a, ha, b, hb, rfl⟩
      have ha' : a = 0 := by
        simpa using ha
      subst ha'
      simpa using hb
    · intro hx
      refine (Set.mem_add).2 ?_
      exact ⟨0, by simp, x, hx, by simp⟩
  calc
    mixedConvexHull ({0} : Set (Fin n → Real)) T = convexHull ℝ (({0} : Set (Fin n → Real)) + ray n T) :=
      hrepr.1
    _ = convexHull ℝ (ray n T) := by simp [hzero]
    _ = cone n T := rfl

/-- Adjoining zero to the convex cone hull of `T` gives the mixed convex hull with
point set `{0}` and direction set `T`. -/
theorem insert_zero_convexCone_hull_eq_mixedConvexHull {n : Nat} (T : Set (Fin n → ℝ)) :
    insert 0 (ConvexCone.hull ℝ T : Set (Fin n → ℝ)) =
      mixedConvexHull ({0} : Set (Fin n → ℝ)) T := by
  exact (insert_zero_convexCone_hull_eq_pointedCone_hull n T).trans
    ((cone_eq_pointedConeHull n T).symm.trans (mixedConvexHull_singleton_zero_eq_cone T).symm)

/-- With point set `{0}` and a nonempty direction set `T`, the point terms of a mixed convex
combination of `m` terms vanish. The remaining sum can be written with exactly `m - 1`
nonnegative coefficients on vectors in `T`. -/
theorem IsMixedConvexCombination.exists_nonnegCombination_of_singleton_zero
    {n m : Nat} (T : Set (Fin n → Real)) (x : Fin n → Real) (hT : T.Nonempty) :
    IsMixedConvexCombination n m ({0} : Set (Fin n → Real)) T x →
      ∃ (y : Fin (m - 1) → Fin n → Real) (c : Fin (m - 1) → Real),
        (∀ j, y j ∈ T) ∧ (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • y j := by
  intro hx
  rcases hx with ⟨k, hk_pos, _hk_le, p, d, a, b, hpS₀, hdS₁, ha, hb, _ha_sum, hx_eq⟩
  have hp0 : ∀ i, p i = 0 := by
    intro i
    simpa using hpS₀ i
  have hpsum0 : (∑ i, a i • p i) = 0 := by
    simp [hp0]
  have hx_dir : x = ∑ j, b j • d j := by
    simpa [hpsum0] using hx_eq
  obtain ⟨r, hr_le, y, c, hy, hc, hsum⟩ :=
    exists_nonnegCombination_of_sum_smul_ray
      (n := n) (ℓ := m - k) (T := T) d b hdS₁ hb
  have hx' : x = ∑ i, c i • y i := by
    calc
      x = ∑ j, b j • d j := hx_dir
      _ = ∑ i, c i • y i := hsum
  have hmk : m - k ≤ m - 1 := Nat.sub_le_sub_left hk_pos m
  have hr : r ≤ m - 1 := le_trans hr_le hmk
  obtain ⟨y', c', hy', hc', hx_final⟩ :=
    pad_nonnegLinearCombination_to_fixed_length (n := n) (r := r) (m := m) (T := T)
      hT y c hy hc hx' hr
  exact ⟨y', c', hy', hc', hx_final⟩

/-- With an empty point set, the mixed convex hull is empty for every direction set. -/
theorem mixedConvexHull_empty_points {n : Nat} (S₁ : Set (Fin n → Real)) :
    mixedConvexHull (n := n) (∅ : Set (Fin n → Real)) S₁ = (∅ : Set (Fin n → Real)) := by
  simpa only [Set.empty_add, convexHull_empty] using
    (mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (∅ : Set (Fin n → ℝ)) S₁).1

/-- A nonempty mixed convex hull has a nonempty set of point generators. -/
theorem points_nonempty_of_mixedConvexHull_nonempty
    {n : ℕ} {S₀ S₁ : Set (Fin n → ℝ)}
    (hMixedNonempty : (mixedConvexHull S₀ S₁).Nonempty) : S₀.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h, mixedConvexHull_empty_points] at hMixedNonempty
  exact Set.not_nonempty_empty hMixedNonempty

/-- A convex set containing `S₀` and receding along `S₁` contains the mixed convex hull. -/
lemma mixedConvexHull_subset_of_convex_of_subset_of_recedes {n : ℕ}
    {S₀ S₁ Ccand : Set (Fin n → ℝ)} (hCconv : Convex ℝ Ccand) (hS₀ : S₀ ⊆ Ccand)
    (hrec :
      ∀ d ∈ S₁, ∀ x ∈ Ccand, ∀ t : ℝ, 0 ≤ t → x + t • d ∈ Ccand) :
    mixedConvexHull (n := n) S₀ S₁ ⊆ Ccand := by
  intro x hx
  have hx' :
      x ∈ ⋂₀ {C : Set (Fin n → ℝ) |
        Convex ℝ C ∧ S₀ ⊆ C ∧
          ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C} := by
    simpa [mixedConvexHull] using hx
  have hCand :
      Ccand ∈ {C : Set (Fin n → ℝ) |
        Convex ℝ C ∧ S₀ ⊆ C ∧
          ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C} := by
    refine ⟨hCconv, hS₀, ?_⟩
    intro d hd x hxC t ht
    exact hrec d hd x hxC t ht
  exact (Set.mem_sInter.1 hx') Ccand hCand

/-- Directions in `S₁` are recession directions of the mixed convex hull. -/
lemma mem_recessionCone_mixedConvexHull_of_mem_directions {n : ℕ}
    {S₀ S₁ : Set (Fin n → ℝ)} {d : Fin n → ℝ} (hd : d ∈ S₁) :
    d ∈ Set.rayRecessionCone ℝ (mixedConvexHull (n := n) S₀ S₁) := by
  intro x hx t ht
  have hx' :
      x ∈ ⋂₀ {C : Set (Fin n → ℝ) |
        Convex ℝ C ∧ S₀ ⊆ C ∧
          ∀ ⦃d⦄, d ∈ S₁ → ∀ ⦃x⦄, x ∈ C → ∀ t : ℝ, 0 ≤ t → x + t • d ∈ C} := by
    simpa [mixedConvexHull] using hx
  refine (Set.mem_sInter.2 ?_)
  intro C hC
  rcases hC with ⟨_hCconv, _hS₀C, hrec⟩
  have hxC : x ∈ C := (Set.mem_sInter.1 hx') C ⟨_hCconv, _hS₀C, hrec⟩
  exact hrec hd hxC t ht

/-- Monotonicity of the mixed convex hull in both arguments. -/
lemma mixedConvexHull_mono {n : ℕ} {S₀ S₁ T₀ T₁ : Set (Fin n → ℝ)}
    (hS₀ : S₀ ⊆ T₀) (hS₁ : S₁ ⊆ T₁) :
    mixedConvexHull (n := n) S₀ S₁ ⊆ mixedConvexHull (n := n) T₀ T₁ := by
  classical
  refine
    mixedConvexHull_subset_of_convex_of_subset_of_recedes (n := n)
      (S₀ := S₀) (S₁ := S₁) (Ccand := mixedConvexHull (n := n) T₀ T₁)
      (convex_mixedConvexHull (n := n) T₀ T₁) ?_ ?_
  ·
    intro x hx
    have hxT : x ∈ T₀ := hS₀ hx
    have hxray : (0 : Fin n → ℝ) ∈ ray n T₁ := by
      exact (Set.mem_insert_iff).2 (Or.inl rfl)
    have hxadd : x + (0 : Fin n → ℝ) ∈ T₀ + ray n T₁ := by
      exact Set.add_mem_add hxT hxray
    have hxadd' : x ∈ T₀ + ray n T₁ := by simpa using hxadd
    exact (add_ray_subset_mixedConvexHull (n := n) T₀ T₁) hxadd'
  · intro d hd x hx t ht
    have hdT : d ∈ T₁ := hS₁ hd
    exact (mem_recessionCone_mixedConvexHull_of_mem_directions (n := n) (S₀ := T₀) (S₁ := T₁)
      (d := d) hdT) hx t ht

/-- Mixed convex hull with empty directions reduces to the usual convex hull. -/
lemma mixedConvexHull_empty_directions_eq_convexHull {n : ℕ} (S₀ : Set (Fin n → ℝ)) :
    mixedConvexHull (n := n) S₀ (∅ : Set (Fin n → ℝ)) = convexHull ℝ S₀ := by
  classical
  have hrepr :=
    mixedConvexHull_eq_conv_add_ray_eq_conv_add_cone (n := n) S₀ (∅ : Set (Fin n → ℝ))
  have hray : ray n (∅ : Set (Fin n → ℝ)) = ({0} : Set (Fin n → ℝ)) := by
    ext x
    constructor
    · intro hx
      have hx' : x = 0 ∨ x ∈ rayNonneg n (∅ : Set (Fin n → ℝ)) := by
        exact Set.mem_insert_iff.mp hx
      cases hx' with
      | inl hx0 =>
          simp [hx0]
      | inr hxray =>
          rcases hxray with ⟨d, hd, t, ht, rfl⟩
          exact hd.elim
    · intro hx
      have hx0 : x = 0 := by simpa [Set.mem_singleton_iff] using hx
      subst hx0
      exact (Set.mem_insert_iff).2 (Or.inl rfl)
  have hadd : S₀ + ({0} : Set (Fin n → ℝ)) = S₀ := by
    ext x
    constructor
    · intro hx
      rcases (Set.mem_add.mp hx) with ⟨a, ha, b, hb, rfl⟩
      have hb0 : b = 0 := by simpa [Set.mem_singleton_iff] using hb
      simpa [hb0] using ha
    · intro hx
      exact Set.mem_add.mpr ⟨x, hx, 0, by simp, by simp⟩
  rw [hrepr.1, hray, hadd]

/-- Every point generator belongs to the mixed convex hull of its points and directions. -/
lemma points_subset_mixedConvexHull
    {d : ℕ} {S₀ S₁ : Set (Fin d → ℝ)} :
    S₀ ⊆ mixedConvexHull (n := d) S₀ S₁ := by
  intro x hx
  refine (Set.mem_sInter).2 ?_
  intro C hC
  have hCprop :
      Convex ℝ C ∧ S₀ ⊆ C ∧
        (∀ ⦃dir⦄, dir ∈ S₁ → ∀ ⦃y⦄, y ∈ C → ∀ t : ℝ, 0 ≤ t → y + t • dir ∈ C) := by
    simpa [mixedConvexHull] using hC
  exact hCprop.2.1 hx
