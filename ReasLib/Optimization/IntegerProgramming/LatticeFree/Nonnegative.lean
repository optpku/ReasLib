/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeFree
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.RecessionCone.Set
import ReasLib.Analysis.Normed.CoordinateDual

/-! Convex sets whose interiors avoid the embedded nonnegative integer lattice. -/

public section

open scoped IntegerVectorNotation NonnegativeIntegerVectorNotation

variable {q : ℕ}

/-- A set in `ℝ^q` is `ℤ_+^q`-free when its interior contains no embedded nonnegative
integer point. -/
@[expose] def is_nonnegative_integer_free (K : Set (Fin q → ℝ)) : Prop :=
  is_free_of (ℤ_+^q) K

/-- `is_nonnegative_integer_free K` unfolds to the assertion that no point of `ℤ_+^q` lies in the
interior of `K`. -/
theorem is_nonnegative_integer_free_iff
    {K : Set (Fin q → ℝ)} :
    is_nonnegative_integer_free K ↔
      ∀ z : Fin q → ℕ, (Nat.cast ∘ z) ∉ interior K := by
  rw [is_nonnegative_integer_free, is_free_of_iff]
  constructor
  · intro h z
    exact h _ ((mem_nonnegativeIntegerVectors_iff_exists).2 ⟨z, rfl⟩)
  · intro h x hx
    rcases (mem_nonnegativeIntegerVectors_iff_exists).1 hx with ⟨z, rfl⟩
    exact h z

/-- If `K` is `ℤ_+^q`-free, then every embedded nonnegative integer point lies outside the
interior of `K`. -/
theorem is_nonnegative_integer_free.not_mem_interior
    {K : Set (Fin q → ℝ)}
    (hK : is_nonnegative_integer_free K)
    {x : Fin q → ℝ}
    (hx : x ∈ ℤ_+^q) :
    x ∉ interior K :=
  is_free_of.not_mem_interior hK hx

/-- A convex set in `ℝ^q` is maximal `ℤ_+^q`-free when it is `ℤ_+^q`-free and admits no strictly
larger convex `ℤ_+^q`-free superset. -/
@[expose] def is_maximal_nonnegative_integer_free (K : Set (Fin q → ℝ)) : Prop :=
  is_maximal_free_of (ℤ_+^q) K

/-- `is_maximal_nonnegative_integer_free K` unfolds to convexity, `ℤ_+^q`-freeness, and
maximality among convex `ℤ_+^q`-free supersets. -/
theorem is_maximal_nonnegative_integer_free_iff
    {K : Set (Fin q → ℝ)} :
    is_maximal_nonnegative_integer_free K ↔
      Convex ℝ K ∧
        is_nonnegative_integer_free K ∧
          ∀ L : Set (Fin q → ℝ),
            K ⊆ L → Convex ℝ L → is_nonnegative_integer_free L → L = K :=
  Iff.rfl

/-- A maximal `ℤ_+^q`-free set is convex. -/
theorem is_maximal_nonnegative_integer_free.convex
    {K : Set (Fin q → ℝ)}
    (hK : is_maximal_nonnegative_integer_free K) :
    Convex ℝ K :=
  is_maximal_free_of.convex hK

/-- A maximal `ℤ_+^q`-free set is `ℤ_+^q`-free. -/
theorem is_maximal_nonnegative_integer_free.free
    {K : Set (Fin q → ℝ)}
    (hK : is_maximal_nonnegative_integer_free K) :
    is_nonnegative_integer_free K :=
  is_maximal_free_of.free hK

/-- Maximality among convex `ℤ_+^q`-free supersets gives equality with any larger convex
`ℤ_+^q`-free superset. -/
theorem is_maximal_nonnegative_integer_free.eq_of_subset
    {K : Set (Fin q → ℝ)}
    (hK : is_maximal_nonnegative_integer_free K)
    {L : Set (Fin q → ℝ)}
    (hKL : K ⊆ L)
    (hL_convex : Convex ℝ L)
    (hL_free : is_nonnegative_integer_free L) :
    L = K :=
  is_maximal_free_of.eq_of_subset hK hKL hL_convex hL_free

/-- The closed halfspace defined by the origin inequality `dotProduct a x ≤ 0`. -/
@[expose] def dotProductHalfspace (a : Fin q → ℝ) : Set (Fin q → ℝ) :=
  {x | dotProduct a x ≤ 0}

/-- A strict origin inequality places a point in the interior of the closed dot-product
halfspace. -/
lemma mem_interior_dotProductHalfspace_of_lt
    {a x : Fin q → ℝ} (hx : dotProduct a x < 0) :
    x ∈ interior (dotProductHalfspace a) := by
  have hcont : Continuous (fun y ↦ dotProduct a y) := by
    rw [← show (dotProductStrongDual a : (Fin q → ℝ) → ℝ) = _ from
      funext (dotProductStrongDual_apply a)]
    exact (dotProductStrongDual a).continuous
  exact lt_subset_interior_le hcont continuous_const hx

/-- For a nonzero normal, the interior of the closed dot-product halfspace is the strict
sublevel set at zero. -/
lemma interior_dotProductHalfspace
    {a : Fin q → ℝ} (ha : a ≠ 0) :
    interior (dotProductHalfspace a) = {x | dotProduct a x < 0} := by
  have hf : dotProductStrongDual a ≠ 0 := by
    intro heq
    apply ha
    funext i
    have h := congrArg (fun f : StrongDual ℝ (Fin q → ℝ) ↦ f (Pi.single i 1)) heq
    simpa [dotProductStrongDual_apply, dotProduct_single_one] using h
  have hopen := (dotProductStrongDual a).isOpenMap_of_ne_zero hf
  have h := hopen.preimage_interior_eq_interior_preimage
    (dotProductStrongDual a).continuous (Set.Iic (0 : ℝ))
  simpa [dotProductHalfspace, Set.preimage, interior_Iic, dotProductStrongDual_apply] using h.symm

/-- `¬ is_lattice_free K` supplies an interior integer witness, hence a
nonempty interior. -/
private lemma nonemptyInterior_of_not_lattice_free
    {K : Set (Fin 2 → ℝ)}
    (hnot : ¬ is_lattice_free K) :
    (interior K).Nonempty := by
  -- Negating lattice-freeness produces an embedded integer point in the interior.
  rw [is_lattice_free_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz⟩
  exact ⟨Int.cast ∘ z, hz⟩

/-- A supporting halfspace with a nonzero nonnegative normal is maximal
`ℤ_+^q`-free and contains a negative integer unit vector in its interior. -/
lemma dotProductHalfspace_maximal_and_not_lattice_free
    {a : Fin q → ℝ}
    (ha_nonneg : 0 ≤ a)
    (ha : a ≠ 0) :
    is_maximal_nonnegative_integer_free (dotProductHalfspace a) ∧
      ¬ is_lattice_free (dotProductHalfspace a) := by
  have hlinear : IsLinearMap ℝ (fun x : Fin q → ℝ ↦ dotProduct a x) :=
    IsLinearMap.mk (dotProduct_add a) (fun c x ↦ dotProduct_smul c a x)
  have hconv : Convex ℝ (dotProductHalfspace a) := by
    -- The halfspace is cut out by a linear inequality.
    simpa [dotProductHalfspace] using
      convex_halfSpace_le hlinear 0
  have hfree : is_nonnegative_integer_free (dotProductHalfspace a) := by
    -- A nonnegative lattice point has nonnegative dot product, so it cannot satisfy the strict
    -- interior inequality.
    rw [is_nonnegative_integer_free_iff]
    intro z hz
    have hz_nonneg : 0 ≤ (Nat.cast ∘ z : Fin q → ℝ) := by
      exact ((mem_nonnegativeIntegerVectors_iff.mp
        ((mem_nonnegativeIntegerVectors_iff_exists).2 ⟨z, rfl⟩))).2
    have hdot_nonneg : 0 ≤ dotProduct a (Nat.cast ∘ z : Fin q → ℝ) :=
      dotProduct_nonneg_of_nonneg ha_nonneg hz_nonneg
    have hdot_lt : dotProduct a (Nat.cast ∘ z : Fin q → ℝ) < 0 := by
      simpa [interior_dotProductHalfspace ha] using hz
    exact (not_lt_of_ge hdot_nonneg) hdot_lt
  have hmax : is_maximal_nonnegative_integer_free (dotProductHalfspace a) := by
    refine is_maximal_nonnegative_integer_free_iff.mpr ⟨hconv, hfree, ?_⟩
    intro L hHL hLconv hLfree
    apply Set.Subset.antisymm
    · intro y hyL
      by_contra hyH
      -- If `y` lies beyond the supporting boundary, then the midpoint of `y` and `-y` forces
      -- the forbidden point `0` into the interior of `L`.
      have hy_pos : 0 < dotProduct a y := by
        simpa [dotProductHalfspace, not_le] using hyH
      have hnegy_lt : dotProduct a (-y) < 0 := by
        simpa using (neg_neg_iff_pos.mpr hy_pos)
      have hnegy_int_H : -y ∈ interior (dotProductHalfspace a) :=
        mem_interior_dotProductHalfspace_of_lt hnegy_lt
      have hnegy_int_L : -y ∈ interior L := interior_mono hHL hnegy_int_H
      have hzero_int : (0 : Fin q → ℝ) ∈ interior L := by
        have hmid :
            (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) ∈ interior L := by
          exact hLconv.combo_self_interior_mem_interior hyL hnegy_int_L (by norm_num)
            (by norm_num) (by ring)
        have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by
          rw [smul_neg, add_neg_cancel]
        rwa [hzero] at hmid
      have hzero_mem : (0 : Fin q → ℝ) ∈ ℤ_+^q := by
        exact (mem_nonnegativeIntegerVectors_iff_exists).2 ⟨0, by funext i; simp⟩
      exact (is_nonnegative_integer_free.not_mem_interior hLfree hzero_mem) hzero_int
    · exact hHL
  have hnot_lattice_free : ¬ is_lattice_free (dotProductHalfspace a) := by
    -- A positive coordinate of `a` exposes a negative unit vector in the interior.
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra! hzero
      exact ha (funext hzero)
    have hi_pos : 0 < a i := lt_of_le_of_ne (ha_nonneg i) (Ne.symm hi)
    have hcast : (Int.cast ∘ Pi.single i (-1 : ℤ) : Fin q → ℝ) = Pi.single i (-1 : ℝ) := by
      funext j
      by_cases hji : j = i <;> simp [hji]
    intro hlf
    apply (is_lattice_free_iff.mp hlf) (Pi.single i (-1 : ℤ))
    apply mem_interior_dotProductHalfspace_of_lt
    rw [hcast, dotProduct_single]
    simpa using (neg_neg_iff_pos.mpr hi_pos)
  exact ⟨hmax, hnot_lattice_free⟩

/-- Once a maximal `ℤ_+^2`-free convex set contains an interior integer
point, maximality against its closure forces the set to be closed. -/
lemma is_maximal_nonnegative_integer_free.isClosed_of_not_lattice_free
    {K : Set (Fin 2 → ℝ)}
    (hK : is_maximal_nonnegative_integer_free K)
    (hnot : ¬ is_lattice_free K) :
    IsClosed K := by
  -- Compare `K` with its closure, which stays `ℤ_+^2`-free because the interior does not change.
  have hconv : Convex ℝ K := is_maximal_nonnegative_integer_free.convex hK
  have hinterior : (interior K).Nonempty := nonemptyInterior_of_not_lattice_free hnot
  have hclosureFree : is_nonnegative_integer_free (closure K) := by
    rw [is_nonnegative_integer_free_iff]
    intro z
    rw [hconv.interior_closure_eq_interior_of_nonempty_interior hinterior]
    exact (is_nonnegative_integer_free_iff.mp
      (is_maximal_nonnegative_integer_free.free hK)) z
  have hclosure_eq : closure K = K :=
    is_maximal_nonnegative_integer_free.eq_of_subset hK subset_closure hconv.closure hclosureFree
  exact closure_eq_iff_isClosed.mp hclosure_eq

/-- If a convex set contains every nonnegative integer point, then it
contains the whole square `[0,2]^2`. -/
private lemma twoSquare_subset_of_containsAllNonnegativeIntegers
    {K : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ K)
    (hints : ∀ n : Fin 2 → ℕ, (Nat.cast ∘ n : Fin 2 → ℝ) ∈ K) :
    Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ (2 : ℝ)) ⊆ K := by
  intro x hx
  let sx : ℝ := x 0 / 2
  let sy : ℝ := x 1 / 2
  let bottom : Fin 2 → ℝ := fun j ↦ if j = 0 then x 0 else 0
  let top : Fin 2 → ℝ := fun j ↦ if j = 0 then x 0 else 2
  have hsx_nonneg : 0 ≤ sx := by
    dsimp [sx]
    exact div_nonneg (hx.1 0) (by positivity)
  have hsx_le_one : sx ≤ 1 := by
    dsimp [sx]
    have hx0_le : x 0 ≤ 2 := hx.2 0
    linarith
  have hsy_nonneg : 0 ≤ sy := by
    dsimp [sy]
    exact div_nonneg (hx.1 1) (by positivity)
  have hsy_le_one : sy ≤ 1 := by
    dsimp [sy]
    have hx1_le : x 1 ≤ 2 := hx.2 1
    linarith
  have hzero_mem : (0 : Fin 2 → ℝ) ∈ K := by
    simpa using hints 0
  have hright_mem : (Nat.cast ∘ fun j : Fin 2 ↦ if j = 0 then 2 else 0 : Fin 2 → ℝ) ∈ K := by
    simpa using hints (fun j : Fin 2 ↦ if j = 0 then 2 else 0)
  have htop_mem : (Nat.cast ∘ fun j : Fin 2 ↦ if j = 1 then 2 else 0 : Fin 2 → ℝ) ∈ K := by
    simpa using hints (fun j : Fin 2 ↦ if j = 1 then 2 else 0)
  have hcorner_mem : (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ K := by
    simpa [Function.comp_def] using hints (fun _ : Fin 2 ↦ 2)
  have hbottom_mem : bottom ∈ K := by
    -- Interpolate along the bottom edge of the square.
    have hcombo :
        (1 - sx) • (0 : Fin 2 → ℝ) + sx • (Nat.cast ∘ fun j : Fin 2 ↦ if j = 0 then 2 else 0 : Fin 2 → ℝ) ∈ K := by
      exact hconv hzero_mem hright_mem (sub_nonneg.mpr hsx_le_one) hsx_nonneg (by ring)
    have hbottom_eq :
        bottom =
          (1 - sx) • (0 : Fin 2 → ℝ) + sx •
            (Nat.cast ∘ fun j : Fin 2 ↦ if j = 0 then 2 else 0 : Fin 2 → ℝ) := by
      ext j
      fin_cases j <;> simp [bottom, sx]
    rw [hbottom_eq]
    exact hcombo
  have htopEdge_mem : top ∈ K := by
    -- Interpolate along the top edge of the square.
    have hcombo :
        (1 - sx) • (Nat.cast ∘ fun j : Fin 2 ↦ if j = 1 then 2 else 0 : Fin 2 → ℝ) + sx •
          (fun _ : Fin 2 ↦ (2 : ℝ)) ∈ K := by
      exact hconv htop_mem hcorner_mem (sub_nonneg.mpr hsx_le_one) hsx_nonneg (by ring)
    have htop_eq :
        top =
          (1 - sx) • (Nat.cast ∘ fun j : Fin 2 ↦ if j = 1 then 2 else 0 : Fin 2 → ℝ) + sx •
            (fun _ : Fin 2 ↦ (2 : ℝ)) := by
      ext j
      fin_cases j <;> simp [top, sx]
      ring
    rw [htop_eq]
    exact hcombo
  -- A second interpolation between the two horizontal edges lands at the desired point.
  have hcombo :
      (1 - sy) • bottom + sy • top ∈ K := by
    exact hconv hbottom_mem htopEdge_mem (sub_nonneg.mpr hsy_le_one) hsy_nonneg (by ring)
  have hx_eq : x = (1 - sy) • bottom + sy • top := by
    ext j
    fin_cases j <;> simp [bottom, top, sy]
    ring
  rw [hx_eq]
  exact hcombo

/-- Containing every nonnegative integer point forces `(1,1)` into the
interior. -/
private lemma oneVector_mem_interior_of_containsAllNonnegativeIntegers
    {K : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ K)
    (hints : ∀ n : Fin 2 → ℕ, (Nat.cast ∘ n : Fin 2 → ℝ) ∈ K) :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ interior K := by
  have hsquare :
      Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ (2 : ℝ)) ⊆ K :=
    twoSquare_subset_of_containsAllNonnegativeIntegers hconv hints
  have hball_subset : Metric.ball (fun _ : Fin 2 ↦ (1 : ℝ)) 1 ⊆ K := by
    intro u hu
    have hu_norm : ‖u - (fun _ : Fin 2 ↦ (1 : ℝ))‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hu_square : u ∈ Set.Icc (0 : Fin 2 → ℝ) (fun _ ↦ (2 : ℝ)) := by
      constructor
      · intro i
        have hi :
            ‖u i - 1‖ ≤ ‖u - (fun _ : Fin 2 ↦ (1 : ℝ))‖ := by
          simpa using norm_le_pi_norm (u - (fun _ : Fin 2 ↦ (1 : ℝ))) i
        have hi_lt : |u i - 1| < 1 := by
          simpa using lt_of_le_of_lt hi hu_norm
        have hbounds := abs_lt.mp hi_lt
        have hpos : 0 < u i := by
          linarith [hbounds.1]
        exact hpos.le
      · intro i
        have hi :
            ‖u i - 1‖ ≤ ‖u - (fun _ : Fin 2 ↦ (1 : ℝ))‖ := by
          simpa using norm_le_pi_norm (u - (fun _ : Fin 2 ↦ (1 : ℝ))) i
        have hi_lt : |u i - 1| < 1 := by
          simpa using lt_of_le_of_lt hi hu_norm
        have hbounds := abs_lt.mp hi_lt
        linarith [hbounds.2]
    exact hsquare hu_square
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp)) hball_subset

/-- A `ℤ_+^2`-free convex set misses at least one nonnegative integer
point. -/
lemma exists_natCast_notMem_of_nonnegative_integer_free
    {K : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ K)
    (hfree : is_nonnegative_integer_free K) :
    ∃ n : Fin 2 → ℕ, (Nat.cast ∘ n : Fin 2 → ℝ) ∉ K := by
  by_contra hno
  push Not at hno
  have hone_int : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ interior K :=
    oneVector_mem_interior_of_containsAllNonnegativeIntegers hconv hno
  have hone_mem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ ℤ_+^2 := by
    exact
      (mem_nonnegativeIntegerVectors_iff_exists).2
        ⟨fun _ : Fin 2 ↦ 1, by
          funext i
          simp⟩
  exact (is_nonnegative_integer_free.not_mem_interior hfree hone_mem) hone_int

/-- If every genuinely new interior point of `L` lies in a patch that is
disjoint from `ℤ_+^2`, then `L` remains `ℤ_+^2`-free. -/
private lemma isNonnegativeIntegerFree_of_interiorDiff_subset_openPatch
    {K L U : Set (Fin 2 → ℝ)}
    (hKfree : is_nonnegative_integer_free K)
    (hnew : interior L \ interior K ⊆ U)
    (hUfree : Disjoint U (ℤ_+^2)) :
    is_nonnegative_integer_free L := by
  rw [is_nonnegative_integer_free_iff] at hKfree ⊢
  intro z hzL
  by_cases hzK : (Nat.cast ∘ z : Fin 2 → ℝ) ∈ interior K
  · exact hKfree z hzK
  · have hzU : (Nat.cast ∘ z : Fin 2 → ℝ) ∈ U := hnew ⟨hzL, hzK⟩
    have hzNonneg : (Nat.cast ∘ z : Fin 2 → ℝ) ∈ ℤ_+^2 :=
      (mem_nonnegativeIntegerVectors_iff_exists).2 ⟨z, rfl⟩
    exact (Set.disjoint_left.mp hUfree) hzU hzNonneg

/-- The difference between a point of `K` and an outside nonnegative integer point
lies outside the lineality space of `K`. -/
private lemma rayToOutsideNonnegativeInteger_not_mem_linealitySpace
    {K : Set (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ}
    (hxK : x ∈ K)
    {n : Fin 2 → ℕ}
    (hnK : (Nat.cast ∘ n : Fin 2 → ℝ) ∉ K) :
    x - (Nat.cast ∘ n : Fin 2 → ℝ) ∉ linealitySpace ℝ K := by
  intro hr
  rw [mem_linealitySpace_iff] at hr
  have hn_mem : x + (-1 : ℝ) • (x - (Nat.cast ∘ n : Fin 2 → ℝ)) ∈ K := hr hxK (-1 : ℝ)
  have hn_eq : x + (-1 : ℝ) • (x - (Nat.cast ∘ n : Fin 2 → ℝ)) = (Nat.cast ∘ n : Fin 2 → ℝ) := by
    funext i
    simp
  exact hnK (hn_eq ▸ hn_mem)

/-- A coordinatewise nonnegative point in `ℝ²` either has a nonintegral
coordinate or is itself an embedded nonnegative integer vector. -/
private lemma frontierPoint_nonintegral_or_nonnegativeInteger
    {b : Fin 2 → ℝ}
    (hb_nonneg : 0 ≤ b) :
    (∃ i : Fin 2, b i ∉ Set.range (Int.cast : ℤ → ℝ)) ∨ b ∈ ℤ_+^2 := by
  -- In dimension two, either one coordinate is already nonintegral or both coordinates are
  -- nonnegative integers.
  by_cases h0 : b 0 ∈ Set.range (Int.cast : ℤ → ℝ)
  · by_cases h1 : b 1 ∈ Set.range (Int.cast : ℤ → ℝ)
    · right
      rw [mem_nonnegativeIntegerVectors_iff_forall]
      intro i
      fin_cases i
      · exact ⟨h0, hb_nonneg 0⟩
      · exact ⟨h1, hb_nonneg 1⟩
    · exact Or.inl ⟨1, h1⟩
  · exact Or.inl ⟨0, h0⟩

/-- The planar polyhedron defined by `0 ≤ x 0 + 2 * x 1 ≤ 2` and `x 0 ≤ 1`. -/
@[expose] def nonnegativeIntegerFreeCounterexample : Set (Fin 2 → ℝ) :=
  {x | 0 ≤ x 0 + 2 * x 1 ∧ x 0 + 2 * x 1 ≤ 2 ∧ x 0 ≤ 1}

/-- Strict satisfaction of the three defining inequalities places a
point in the interior of the counterexample region. -/
private lemma mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
    {x : Fin 2 → ℝ}
    (hlower : 0 < x 0 + 2 * x 1)
    (hupper : x 0 + 2 * x 1 < 2)
    (hright : x 0 < 1) :
    x ∈ interior nonnegativeIntegerFreeCounterexample := by
  let U : Set (Fin 2 → ℝ) := {y | 0 < y 0 + 2 * y 1 ∧ y 0 + 2 * y 1 < 2 ∧ y 0 < 1}
  have hUOpen : IsOpen U := by
    -- Each strict affine inequality defines an open halfspace.
    have hlinear : Continuous fun y : Fin 2 → ℝ ↦ y 0 + 2 * y 1 := by
      fun_prop
    have hcoord : Continuous fun y : Fin 2 → ℝ ↦ y 0 := by
      fun_prop
    simpa only [U, Set.ofPred_and] using
      (isOpen_lt continuous_const hlinear).inter
        ((isOpen_lt hlinear continuous_const).inter (isOpen_lt hcoord continuous_const))
  have hUSubset : U ⊆ nonnegativeIntegerFreeCounterexample := by
    intro y hy
    exact ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  -- The strict system is an open neighborhood contained in the closed region.
  exact interior_maximal hUSubset hUOpen ⟨hlower, hupper, hright⟩

/-- The explicit three-facet counterexample region is convex. -/
private lemma nonnegativeIntegerFreeCounterexample_convex :
    Convex ℝ nonnegativeIntegerFreeCounterexample := by
  intro x hx y hy a b ha hb hab
  simp only [nonnegativeIntegerFreeCounterexample, Set.mem_ofPred_eq] at hx hy ⊢
  have hlowerX : 0 ≤ a * (x 0 + 2 * x 1) := mul_nonneg ha hx.1
  have hlowerY : 0 ≤ b * (y 0 + 2 * y 1) := mul_nonneg hb hy.1
  have hupperX : a * (x 0 + 2 * x 1) ≤ a * 2 :=
    mul_le_mul_of_nonneg_left hx.2.1 ha
  have hupperY : b * (y 0 + 2 * y 1) ≤ b * 2 :=
    mul_le_mul_of_nonneg_left hy.2.1 hb
  have hrightX : a * x 0 ≤ a * 1 := mul_le_mul_of_nonneg_left hx.2.2 ha
  have hrightY : b * y 0 ≤ b * 1 := mul_le_mul_of_nonneg_left hy.2.2 hb
  -- Distribute the convex combination through each of the three affine inequalities.
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- The planar polyhedron cut out by the slab and coordinate bound has no
nonnegative integer point in its interior. -/
private lemma nonnegativeIntegerFreeCounterexample_free :
    is_nonnegative_integer_free nonnegativeIntegerFreeCounterexample := by
  rw [is_nonnegative_integer_free_iff]
  intro z hz
  have strictBound (f : StrongDual ℝ (Fin 2 → ℝ)) (hf : f ≠ 0) (d : ℝ)
      (hsub : nonnegativeIntegerFreeCounterexample ⊆ f ⁻¹' Set.Iic d) :
      f (Nat.cast ∘ z) < d := by
    have hz' := interior_mono hsub hz
    rwa [← (f.isOpenMap_of_ne_zero hf).preimage_interior_eq_interior_preimage
      f.continuous, interior_Iic] at hz'
  have hne (a : Fin 2 → ℝ) (ha : a 0 ≠ 0) : dotProductStrongDual a ≠ 0 := by
    intro h
    apply ha
    have h' := congrArg (fun f : StrongDual ℝ (Fin 2 → ℝ) ↦ f (Pi.single 0 1)) h
    simpa [dotProductStrongDual_apply, dotProduct_single_one] using h'
  have hlowerDot := strictBound (dotProductStrongDual ![-1, -2]) (hne _ (by norm_num)) 0
    (by
      intro x hx
      change 0 ≤ x 0 + 2 * x 1 ∧ _ at hx
      change dotProductStrongDual ![-1, -2] x ≤ 0
      simp [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two]
      linarith [hx.1])
  have hupperDot := strictBound (dotProductStrongDual ![1, 2]) (hne _ (by norm_num)) 2
    (by
      intro x hx
      change dotProductStrongDual ![1, 2] x ≤ 2
      simpa [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two] using hx.2.1)
  have hrightDot := strictBound (dotProductStrongDual ![1, 0]) (hne _ (by norm_num)) 1
    (by
      intro x hx
      change dotProductStrongDual ![1, 0] x ≤ 1
      simpa [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two] using hx.2.2)
  have hlower : 0 < (z 0 : ℝ) + 2 * (z 1 : ℝ) := by
    simp [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two] at hlowerDot
    linarith
  have hupper : (z 0 : ℝ) + 2 * (z 1 : ℝ) < 2 := by
    simpa [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two] using hupperDot
  have hright : (z 0 : ℝ) < 1 := by
    simpa [dotProductStrongDual_apply, dotProduct, Fin.sum_univ_two] using hrightDot
  have hz0lt : z 0 < 1 := by exact_mod_cast hright
  have hz0 : z 0 = 0 := by omega
  have hz1posReal : 0 < (z 1 : ℝ) := by
    rw [hz0, Nat.cast_zero, zero_add] at hlower
    linarith
  have hz1ltReal : (z 1 : ℝ) < 1 := by
    rw [hz0] at hupper
    norm_num at hupper ⊢
    linarith
  have hz1pos : 0 < z 1 := by exact_mod_cast hz1posReal
  have hz1lt : z 1 < 1 := by exact_mod_cast hz1ltReal
  omega

/-- One can move a positive distance from a point in any prescribed
direction while remaining in an open set. -/
private lemma exists_pos_extrapolation_mem_open
    {U : Set (Fin 2 → ℝ)}
    {z y : Fin 2 → ℝ}
    (hU : IsOpen U)
    (hz : z ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ z + ε • (z - y) ∈ U := by
  have hcontinuous : Continuous fun ε : ℝ ↦ z + ε • (z - y) := by
    fun_prop
  have heventually :
      ∀ᶠ ε in nhds (0 : ℝ), z + ε • (z - y) ∈ U := by
    -- Continuity pulls the open neighborhood of `z` back to a neighborhood of zero.
    exact hcontinuous.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hz))
  rcases Metric.eventually_nhds_iff.mp heventually with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  -- A positive half-radius lies in the neighborhood supplied by continuity.
  rw [Real.dist_eq]
  rw [sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

/-- A convex enlargement containing an extrapolated interior point
must contain the original boundary point in its interior. -/
private lemma mem_interior_of_extrapolatedInteriorPoint
    {L : Set (Fin 2 → ℝ)}
    (hLconv : Convex ℝ L)
    {z y : Fin 2 → ℝ}
    (hyL : y ∈ L)
    {ε : ℝ}
    (hε : 0 < ε)
    (hextrapolated : z + ε • (z - y) ∈ interior L) :
    z ∈ interior L := by
  let α : ℝ := 1 / (1 + ε)
  let β : ℝ := ε / (1 + ε)
  have hdenom : 0 < 1 + ε := by linarith
  have hα : 0 < α := by
    dsimp [α]
    positivity
  have hβ : 0 ≤ β := by
    dsimp [β]
    positivity
  have hsum : α + β = 1 := by
    dsimp [α, β]
    field_simp [hdenom.ne']
  have hcombo :=
    hLconv.combo_interior_self_mem_interior hextrapolated hyL hα hβ hsum
  have hcomboEq : α • (z + ε • (z - y)) + β • y = z := by
    -- The chosen barycentric coefficients undo the extrapolation exactly.
    ext i
    dsimp [α, β]
    field_simp [hdenom.ne']
    ring
  rwa [hcomboEq] at hcombo

/-- The explicit three-facet region is maximal among convex
`ℤ_+^2`-free sets. -/
lemma nonnegativeIntegerFreeCounterexample_maximal :
    is_maximal_nonnegative_integer_free nonnegativeIntegerFreeCounterexample := by
  refine is_maximal_nonnegative_integer_free_iff.mpr
    ⟨nonnegativeIntegerFreeCounterexample_convex, nonnegativeIntegerFreeCounterexample_free, ?_⟩
  intro L hKL hLconv hLfree
  apply Set.Subset.antisymm
  · intro y hyL
    by_contra hyK
    by_cases hlower : 0 ≤ y 0 + 2 * y 1
    · by_cases hupper : y 0 + 2 * y 1 ≤ 2
      · have hright : 1 < y 0 := by
          have : ¬ y 0 ≤ 1 := by
            intro hyRight
            exact hyK ⟨hlower, hupper, hyRight⟩
          exact lt_of_not_ge this
        let z : Fin 2 → ℝ := ![1, 0]
        let U : Set (Fin 2 → ℝ) := {v | 0 < v 0 + 2 * v 1 ∧ v 0 + 2 * v 1 < 2}
        have hlinear : Continuous fun v : Fin 2 → ℝ ↦ v 0 + 2 * v 1 := by
          fun_prop
        have hUOpen : IsOpen U := by
          -- The two strict slab inequalities form an open neighborhood of the facet witness.
          simpa only [U, Set.ofPred_and] using
            (isOpen_lt continuous_const hlinear).inter
              (isOpen_lt hlinear continuous_const)
        have hzU : z ∈ U := by
          norm_num [z, U]
        rcases exists_pos_extrapolation_mem_open hUOpen hzU with
          ⟨ε, hε, hextrapolatedU⟩
        have hextrapolatedRight :
            (z + ε • (z - y)) 0 < 1 := by
          -- Crossing the vertical facet makes every positive extrapolation point inward.
          have hproduct : ε * (1 - y 0) < 0 :=
            mul_neg_of_pos_of_neg hε (sub_neg.mpr hright)
          simp only [z, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul]
          linarith
        have hextrapolatedInterior :
            z + ε • (z - y) ∈ interior nonnegativeIntegerFreeCounterexample := by
          rcases hextrapolatedU with ⟨hextrapolatedLower, hextrapolatedUpper⟩
          exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
            hextrapolatedLower hextrapolatedUpper hextrapolatedRight
        have hzInteriorL : z ∈ interior L :=
          mem_interior_of_extrapolatedInteriorPoint hLconv hyL hε
            (interior_mono hKL hextrapolatedInterior)
        have hzNonnegative : z ∈ ℤ_+^2 := by
          refine (mem_nonnegativeIntegerVectors_iff_exists).2 ⟨![1, 0], ?_⟩
          ext i
          fin_cases i <;> simp [z]
        exact (is_nonnegative_integer_free.not_mem_interior hLfree hzNonnegative) hzInteriorL
      · have hupper' : 2 < y 0 + 2 * y 1 := lt_of_not_ge hupper
        let z : Fin 2 → ℝ := ![0, 1]
        let U : Set (Fin 2 → ℝ) := {v | 0 < v 0 + 2 * v 1 ∧ v 0 < 1}
        have hlinear : Continuous fun v : Fin 2 → ℝ ↦ v 0 + 2 * v 1 := by
          fun_prop
        have hcoord : Continuous fun v : Fin 2 → ℝ ↦ v 0 := by
          fun_prop
        have hUOpen : IsOpen U := by
          -- The lower slab and right-hand inequalities are strict at the upper witness.
          simpa only [U, Set.ofPred_and] using
            (isOpen_lt continuous_const hlinear).inter
              (isOpen_lt hcoord continuous_const)
        have hzU : z ∈ U := by
          norm_num [z, U]
        rcases exists_pos_extrapolation_mem_open hUOpen hzU with
          ⟨ε, hε, hextrapolatedU⟩
        have hextrapolatedUpper :
            (z + ε • (z - y)) 0 + 2 * (z + ε • (z - y)) 1 < 2 := by
          -- Crossing the upper slab facet makes every positive extrapolation point inward.
          have hproduct : ε * (2 - (y 0 + 2 * y 1)) < 0 :=
            mul_neg_of_pos_of_neg hε (sub_neg.mpr hupper')
          simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul]
          nlinarith
        have hextrapolatedInterior :
            z + ε • (z - y) ∈ interior nonnegativeIntegerFreeCounterexample := by
          rcases hextrapolatedU with ⟨hextrapolatedLower, hextrapolatedRight⟩
          exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
            hextrapolatedLower hextrapolatedUpper hextrapolatedRight
        have hzInteriorL : z ∈ interior L :=
          mem_interior_of_extrapolatedInteriorPoint hLconv hyL hε
            (interior_mono hKL hextrapolatedInterior)
        have hzNonnegative : z ∈ ℤ_+^2 := by
          refine (mem_nonnegativeIntegerVectors_iff_exists).2 ⟨![0, 1], ?_⟩
          ext i
          fin_cases i <;> simp [z]
        exact (is_nonnegative_integer_free.not_mem_interior hLfree hzNonnegative) hzInteriorL
    · have hlower' : y 0 + 2 * y 1 < 0 := lt_of_not_ge hlower
      let z : Fin 2 → ℝ := 0
      let U : Set (Fin 2 → ℝ) := {v | v 0 + 2 * v 1 < 2 ∧ v 0 < 1}
      have hlinear : Continuous fun v : Fin 2 → ℝ ↦ v 0 + 2 * v 1 := by
        fun_prop
      have hcoord : Continuous fun v : Fin 2 → ℝ ↦ v 0 := by
        fun_prop
      have hUOpen : IsOpen U := by
        -- The upper slab and right-hand inequalities are strict at the lower witness.
        simpa only [U, Set.ofPred_and] using
          (isOpen_lt hlinear continuous_const).inter
            (isOpen_lt hcoord continuous_const)
      have hzU : z ∈ U := by
        norm_num [z, U]
      rcases exists_pos_extrapolation_mem_open hUOpen hzU with
        ⟨ε, hε, hextrapolatedU⟩
      have hextrapolatedLower :
          0 < (z + ε • (z - y)) 0 + 2 * (z + ε • (z - y)) 1 := by
        -- Crossing the lower slab facet makes every positive extrapolation point inward.
        have hproduct : 0 < ε * (-(y 0 + 2 * y 1)) :=
          mul_pos hε (neg_pos.mpr hlower')
        simp only [z, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        nlinarith
      have hextrapolatedInterior :
          z + ε • (z - y) ∈ interior nonnegativeIntegerFreeCounterexample := by
        rcases hextrapolatedU with ⟨hextrapolatedUpper, hextrapolatedRight⟩
        exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
          hextrapolatedLower hextrapolatedUpper hextrapolatedRight
      have hzInteriorL : z ∈ interior L :=
        mem_interior_of_extrapolatedInteriorPoint hLconv hyL hε
          (interior_mono hKL hextrapolatedInterior)
      have hzNonnegative : z ∈ ℤ_+^2 := by
        exact (mem_nonnegativeIntegerVectors_iff_exists).2 ⟨0, by funext i; simp [z]⟩
      exact (is_nonnegative_integer_free.not_mem_interior hLfree hzNonnegative) hzInteriorL
  · exact hKL

/-- The integer point `(-1,1)` lies in the interior of the explicit
maximal `ℤ_+^2`-free region. -/
lemma nonnegativeIntegerFreeCounterexample_notLatticeFree :
    ¬ is_lattice_free nonnegativeIntegerFreeCounterexample := by
  intro hLatticeFree
  have hforbidden := (is_lattice_free_iff.mp hLatticeFree) (![-1, 1] : Fin 2 → ℤ)
  apply hforbidden
  -- All three defining inequalities are strict at `(-1,1)`.
  exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
    (by norm_num) (by norm_num) (by norm_num)

/-- The explicit maximal-free region has an interior point in the
positive cone for the product order. -/
private lemma nonnegativeIntegerFreeCounterexample_meetsPositiveOrthant :
    ¬ Disjoint (interior nonnegativeIntegerFreeCounterexample) (Set.Ioi (0 : Fin 2 → ℝ)) := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hpInterior : p ∈ interior nonnegativeIntegerFreeCounterexample := by
    -- The point `(1/4,1/4)` strictly satisfies all three facet inequalities.
    exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  have hpPositive : p ∈ Set.Ioi (0 : Fin 2 → ℝ) := by
    constructor
    · intro i
      norm_num [p]
    · intro hpLe
      have hpZero := hpLe 0
      norm_num [p] at hpZero
  intro hDisjoint
  exact (Set.disjoint_left.mp hDisjoint) hpInterior hpPositive

/-- The three-facet polyhedron is not an origin halfspace with a nonzero nonnegative normal. -/
private lemma nonnegativeIntegerFreeCounterexample_not_supportingHalfspace :
    ¬ ∃ a : Fin 2 → ℝ, 0 ≤ a ∧ a ≠ 0 ∧
      nonnegativeIntegerFreeCounterexample = dotProductHalfspace a := by
  rintro ⟨a, haNonnegative, haNonzero, hEq⟩
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 4
  have hpInterior : p ∈ interior nonnegativeIntegerFreeCounterexample := by
    exact mem_interior_nonnegativeIntegerFreeCounterexample_of_strict
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  have hpInteriorHalfspace : p ∈ interior (dotProductHalfspace a) := by
    rwa [← hEq]
  have hpDotNegative : dotProduct a p < 0 := by
    simpa [interior_dotProductHalfspace haNonzero] using hpInteriorHalfspace
  have hpNonnegative : 0 ≤ p := by
    intro i
    norm_num [p]
  -- Nonnegative vectors have nonnegative dot product, contradicting halfspace interiority.
  exact (not_lt_of_ge (dotProduct_nonneg_of_nonneg haNonnegative hpNonnegative)) hpDotNegative

/-- The three-facet maximal `ℤ_+^2`-free polyhedron refutes the equivalence between failure
of ordinary lattice-freeness and being an origin halfspace with a nonzero nonnegative normal
within the class of maximal `ℤ_+^2`-free sets. -/
lemma nonnegativeIntegerFreeCounterexample_refutes_halfspace_iff :
    ¬ (is_maximal_nonnegative_integer_free nonnegativeIntegerFreeCounterexample ∧
        ¬ is_lattice_free nonnegativeIntegerFreeCounterexample ↔
      ∃ a : Fin 2 → ℝ, 0 ≤ a ∧ a ≠ 0 ∧
        nonnegativeIntegerFreeCounterexample = dotProductHalfspace a) := by
  intro hClassification
  have hHalfspace := hClassification.mp
    ⟨nonnegativeIntegerFreeCounterexample_maximal,
      nonnegativeIntegerFreeCounterexample_notLatticeFree⟩
  exact nonnegativeIntegerFreeCounterexample_not_supportingHalfspace hHalfspace

/-- A maximal nonnegative-integer-free set can fail ordinary lattice-freeness and have
interior meeting the positive cone for the product order. -/
lemma not_forall_disjoint_positiveCone_of_maximal_nonnegative_integer_free :
    ¬ ∀ K : Set (Fin 2 → ℝ),
      is_maximal_nonnegative_integer_free K →
        ¬ is_lattice_free K → Disjoint (interior K) (Set.Ioi (0 : Fin 2 → ℝ)) := by
  intro hDisjoint
  -- Specializing the proposed principle to the explicit three-facet region contradicts its
  -- verified positive interior point.
  exact nonnegativeIntegerFreeCounterexample_meetsPositiveOrthant
    (hDisjoint nonnegativeIntegerFreeCounterexample
      nonnegativeIntegerFreeCounterexample_maximal
      nonnegativeIntegerFreeCounterexample_notLatticeFree)

/-- Each standard basis vector lies in the positive cone `Set.Ioi 0`
for the product order on `ℝ²`. -/
private lemma standardBasis_mem_positiveOrthant
    (i : Fin 2) :
    Pi.single i (1 : ℝ) ∈ Set.Ioi (0 : Fin 2 → ℝ) := by
  -- In the product order, `0 < eᵢ` means `eᵢ` is coordinatewise nonnegative and not zero.
  constructor
  · intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single]
    · simp [Pi.single, hji]
  · intro hle
    have : (1 : ℝ) ≤ 0 := by
      simpa [Pi.single] using hle i
    linarith

/-- Positive multiples of a standard basis vector belong to the product-order cone `Set.Ioi 0`.
-/
private lemma positiveMultiple_standardBasis_mem_positiveOrthant
    {i : Fin 2}
    {t : ℝ}
    (ht : 0 < t) :
    t • Pi.single i (1 : ℝ) ∈ Set.Ioi (0 : Fin 2 → ℝ) := by
  -- Positive scaling preserves coordinatewise nonnegativity and keeps the vector nonzero.
  constructor
  · intro j
    by_cases hji : j = i
    · subst hji
      simp [Pi.single, ht.le]
    · simp [Pi.single, hji]
  · intro hle
    have : t ≤ 0 := by
      simpa [Pi.single] using hle i
    linarith

/-- Separating `interior K` from the product-order positive cone yields a nonzero
nonnegative normal whose origin halfspace contains the closed convex set `K`. -/
private lemma separatorVector_of_disjointPositiveCone
    {K : Set (Fin 2 → ℝ)}
    (hconv : Convex ℝ K)
    (_hclosed : IsClosed K)
    (hinterior : (interior K).Nonempty)
    (hdisj : Disjoint (interior K) (Set.Ioi (0 : Fin 2 → ℝ))) :
    ∃ a : Fin 2 → ℝ, 0 ≤ a ∧ a ≠ 0 ∧ K ⊆ dotProductHalfspace a := by
  have horthConvex : Convex ℝ (Set.Ioi (0 : Fin 2 → ℝ)) := by
    intro x hx y hy α β hα hβ hsum
    change 0 < x at hx
    change 0 < y at hy
    change 0 < α • x + β • y
    refine ⟨fun i ↦ add_nonneg (mul_nonneg hα (hx.le i)) (mul_nonneg hβ (hy.le i)), ?_⟩
    intro hle
    by_cases hαpos : 0 < α
    · exact hx.not_ge fun i ↦ by
        have hi : α * x i + β * y i ≤ 0 := hle i
        have hyi := mul_nonneg hβ (hy.le i)
        exact nonpos_of_mul_nonpos_right (by linarith) hαpos
    · have hβpos : 0 < β := by
        have hαzero := le_antisymm (le_of_not_gt hαpos) hα
        linarith
      exact hy.not_ge fun i ↦ by
        have hi : α * x i + β * y i ≤ 0 := hle i
        have hxi := mul_nonneg hα (hx.le i)
        exact nonpos_of_mul_nonpos_right (by linarith) hβpos
  have horthNonempty : (Set.Ioi (0 : Fin 2 → ℝ)).Nonempty :=
    ⟨Pi.single 0 (1 : ℝ), standardBasis_mem_positiveOrthant 0⟩
  have hsep :
      ∃ (f : StrongDual ℝ (Fin 2 → ℝ)) (u : ℝ),
        f ≠ 0 ∧ (∀ x ∈ K, f x ≤ u) ∧ ∀ x ∈ Set.Ioi (0 : Fin 2 → ℝ), u ≤ f x := by
    simpa using
      geometric_hahn_banach_of_nonempty_interior hconv horthConvex hdisj hinterior horthNonempty
  rcases hsep with ⟨f, u, hfne, hKle, horth_le⟩
  let a : Fin 2 → ℝ := fun i ↦ f (Pi.single i 1)
  have hrepr : ∀ x : Fin 2 → ℝ, f x = dotProduct a x := by
    -- Repackage the separating functional by its basis coefficients.
    intro x
    rw [dotProduct_comm]
    exact f.apply_eq_dotProduct_single x
  have ha_nonneg : 0 ≤ a := by
    intro i
    -- A negative basis coefficient would violate the lower bound on sufficiently large positive
    -- multiples of that basis vector.
    by_contra hneg
    let t : ℝ := (|u| + 1) / (-a i)
    have ht_pos : 0 < t := by
      dsimp [t]
      have hai_neg : a i < 0 := not_le.mp hneg
      have : 0 < -a i := by linarith
      exact div_pos (by positivity) this
    have ht_mem : t • Pi.single i (1 : ℝ) ∈ Set.Ioi (0 : Fin 2 → ℝ) :=
      positiveMultiple_standardBasis_mem_positiveOrthant ht_pos
    have hu_le : u ≤ f (t • Pi.single i (1 : ℝ)) := horth_le _ ht_mem
    have hai_ne : a i ≠ 0 := by
      have hai_neg : a i < 0 := not_le.mp hneg
      exact ne_of_lt hai_neg
    have hcalc : f (t • Pi.single i (1 : ℝ)) = -(|u| + 1) := by
      -- Choosing `t` forces the `i`-th basis value to drive the functional strictly below `u`.
      calc
        f (t • Pi.single i (1 : ℝ)) = t * a i := by
          simp [a, map_smul, smul_eq_mul]
        _ = -(|u| + 1) := by
          dsimp [t]
          field_simp [hai_ne]
    have hu_lt : -(|u| + 1) < u := by
      have habs : -|u| ≤ u := neg_abs_le u
      linarith
    exact (not_lt_of_ge hu_le) (by simpa [hcalc] using hu_lt)
  have ha_ne : a ≠ 0 := by
    -- If every basis coefficient vanished, then the separating functional itself would vanish.
    intro ha_zero
    apply hfne
    ext x
    simpa [ha_zero] using hrepr x
  have hu_nonpos : u ≤ 0 := by
    by_contra hu_pos
    have hu_pos' : 0 < u := not_le.mp hu_pos
    obtain ⟨i, hi_ne⟩ : ∃ i, a i ≠ 0 := by
      by_contra hzero
      apply ha_ne
      ext i
      by_contra hi_zero
      exact hzero ⟨i, hi_zero⟩
    have hi_pos : 0 < a i := lt_of_le_of_ne (ha_nonneg i) (Ne.symm hi_ne)
    let ε : ℝ := u / (2 * a i)
    have hεpos : 0 < ε := by
      dsimp [ε]
      exact div_pos hu_pos' (by positivity)
    have hε_mem : ε • Pi.single i (1 : ℝ) ∈ Set.Ioi (0 : Fin 2 → ℝ) :=
      positiveMultiple_standardBasis_mem_positiveOrthant hεpos
    have hu_le : u ≤ f (ε • Pi.single i (1 : ℝ)) := horth_le _ hε_mem
    have hcalc : f (ε • Pi.single i (1 : ℝ)) = u / 2 := by
      -- Scaling a positive basis vector downward pushes the separating lower bound below itself.
      calc
        f (ε • Pi.single i (1 : ℝ)) = ε * a i := by
          simp [a, map_smul, smul_eq_mul]
        _ = u / 2 := by
          dsimp [ε]
          field_simp [hi_ne]
    have : u ≤ u / 2 := by
      simpa [hcalc] using hu_le
    linarith
  refine ⟨a, ha_nonneg, ha_ne, ?_⟩
  intro x hx
  -- The separating inequality on `K` collapses to the supporting halfspace once `u ≤ 0`.
  have hxle : f x ≤ 0 := (hKle x hx).trans hu_nonpos
  simpa [dotProductHalfspace, hrepr x] using hxle

/-- A planar origin halfspace with a nonzero nonnegative normal is maximal among convex
sets avoiding interior nonnegative integer vectors, and contains an interior integer vector. -/
theorem maximal_nonnegative_integer_free_and_not_lattice_free_of_halfspace
    {K : Set (Fin 2 → ℝ)} :
    (∃ a : Fin 2 → ℝ, a ∈ Set.Ici (0 : Fin 2 → ℝ) \ {0} ∧ K = dotProductHalfspace a) →
      is_maximal_nonnegative_integer_free K ∧ ¬ is_lattice_free K := by
  rintro ⟨a, ha_mem, rfl⟩
  have ha_nonneg : 0 ≤ a := ha_mem.1
  have ha : a ≠ 0 := by
    simpa using ha_mem.2
  exact dotProductHalfspace_maximal_and_not_lattice_free ha_nonneg ha
