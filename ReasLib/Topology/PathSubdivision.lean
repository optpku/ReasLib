/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic

/-!
# Subdivisions subordinate to open covers

A path admits a finite, strictly increasing subdivision of its parameter interval such
that each truncated path lies in a single member of a given open cover. For reparametrized
subpaths, the module gives both a monotone sequence of break points eventually equal to 1
and finite subdivision data.

A continuous map from the unit square admits a finite grid with a common subdivision on
both axes, with each closed cell mapping into one member of the cover.
-/

universe u v

open unitInterval

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

public section

private lemma first_terminal_addNSMul_strictMono {δ : ℝ} (hδ : 0 < δ) :
    StrictMono
      (fun k : Fin (Nat.ceil (1 / δ) + 1) ↦
        Set.Icc.addNSMul zero_le_one δ k) := by
  let N : ℕ := Nat.ceil (1 / δ)
  let g : Fin (N + 1) → I := fun k ↦ Set.Icc.addNSMul zero_le_one δ k.1
  have hmono : Monotone (fun n : ℕ ↦ Set.Icc.addNSMul zero_le_one δ n) :=
    Set.Icc.monotone_addNSMul zero_le_one hδ.le
  have hg : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro k
    change Set.Icc.addNSMul zero_le_one δ k.1 < Set.Icc.addNSMul zero_le_one δ k.succ.1
    have hk_lt_div : (k.1 : ℝ) < 1 / δ := by
      -- Indices below `⌈1 / δ⌉₊` lie strictly before the terminal time.
      exact (Nat.lt_ceil).1 (by simpa [N] using k.is_lt)
    have hk_lt_one : ((k.1 : ℕ) • δ : ℝ) < 1 := by
      -- On this prefix, repeated addition by `δ` has not yet reached `1`.
      simpa [nsmul_eq_mul] using (lt_div_iff₀ hδ).mp hk_lt_div
    have hle :
        Set.Icc.addNSMul zero_le_one δ k.1 ≤ Set.Icc.addNSMul zero_le_one δ k.succ.1 := by
      simpa using hmono (Nat.le_succ k.1)
    refine lt_of_le_of_ne hle ?_
    intro hEq
    have hk_lt_one : (k.1 : ℕ) • δ < (1 : ℝ) := by
      simpa [nsmul_eq_mul] using (lt_div_iff₀ hδ).mp hk_lt_div
    have hk_succ_lt_one : (k.succ.1 : ℕ) • δ < (1 : ℝ) := by
      -- If two consecutive points were equal, the later one would also lie below `1`.
      have hEq_coe_subtype :
          (Set.Icc.addNSMul zero_le_one δ k.1 : ℝ) =
            (Set.Icc.addNSMul zero_le_one δ k.succ.1 : ℝ) :=
        congrArg (fun z : I ↦ (z : ℝ)) hEq
      have hk_mem : ((k.1 : ℕ) • δ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · exact hk_lt_one.le
      have hk_val :
          Set.Icc.addNSMul zero_le_one δ k.1 = ⟨(k.1 : ℕ) • δ, hk_mem⟩ := by
        simpa [Set.Icc.addNSMul, zero_add] using
          (Set.projIcc_of_mem (h := zero_le_one) hk_mem)
      have hk_succ_ne_one : Set.Icc.addNSMul zero_le_one δ k.succ.1 ≠ 1 := by
        intro hk_succ_eq
        have hk_eq_one : Set.Icc.addNSMul zero_le_one δ k.1 = 1 := hEq.trans hk_succ_eq
        have hk_eq_one_coe : ((k.1 : ℕ) • δ : ℝ) = 1 := by
          rw [hk_val] at hk_eq_one
          exact congrArg (fun z : I ↦ (z : ℝ)) hk_eq_one
        linarith
      refine lt_of_not_ge ?_
      intro hk_ge_one
      exact hk_succ_ne_one (by
        simpa [Set.Icc.addNSMul, zero_add] using
          (projIcc_eq_one (x := (k.succ.1 : ℕ) • δ)).2 hk_ge_one)
    have hk_mem : ((k.1 : ℕ) • δ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · exact hk_lt_one.le
    have hk_succ_mem : ((k.succ.1 : ℕ) • δ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · exact hk_succ_lt_one.le
    have hk_val :
        Set.Icc.addNSMul zero_le_one δ k.1 = ⟨(k.1 : ℕ) • δ, hk_mem⟩ := by
      -- On the unsaturated prefix, `addNSMul` is just repeated addition by `δ`.
      simpa [Set.Icc.addNSMul, zero_add] using
        (Set.projIcc_of_mem (h := zero_le_one) hk_mem)
    have hk_succ_val :
        Set.Icc.addNSMul zero_le_one δ k.succ.1 = ⟨(k.succ.1 : ℕ) • δ, hk_succ_mem⟩ := by
      simpa [Set.Icc.addNSMul, zero_add] using
        (Set.projIcc_of_mem (h := zero_le_one) hk_succ_mem)
    have hEq_coe_raw :
        (Set.Icc.addNSMul zero_le_one δ k.1 : ℝ) =
          (Set.Icc.addNSMul zero_le_one δ k.succ.1 : ℝ) :=
      congrArg (fun z : I ↦ (z : ℝ)) hEq
    have hEq_coe : ((k.1 : ℕ) • δ : ℝ) = ((k.succ.1 : ℕ) • δ : ℝ) := by
      rw [hk_val, hk_succ_val] at hEq_coe_raw
      simpa using hEq_coe_raw
    have hEq_add : ((k.1 : ℕ) • δ : ℝ) = ((k.1 : ℕ) • δ : ℝ) + δ := by
      calc
        ((k.1 : ℕ) • δ : ℝ) = ((k.succ.1 : ℕ) • δ : ℝ) := hEq_coe
        _ = ((k.1 : ℕ) • δ : ℝ) + δ := by
          simpa using (succ_nsmul (a := δ) (n := k.1))
    linarith
  simpa [N, g]

/-- The range of a path truncated to an interval is contained in the image of that interval under the original path. -/
lemma truncate_range_subset_image_Icc {x y : X} (γ : Path x y) {a b : I} (hab : a ≤ b) :
    Set.range (γ.truncate a b) ⊆ γ '' Set.Icc a b := by
  intro z hz
  rcases hz with ⟨s, rfl⟩
  let u : ℝ := min (max (s : ℝ) a) b
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by
      dsimp [u]
      exact le_min (le_trans a.2.1 (le_max_right _ _)) b.2.1, by
      dsimp [u]
      exact le_trans (min_le_left _ _) (max_le s.2.2 a.2.2)⟩
  let uI : I := ⟨u, hu⟩
  have hu_ab : uI ∈ Set.Icc a b := by
    exact ⟨by
      change (a : ℝ) ≤ u
      dsimp [u]
      exact le_min (le_max_right _ _) hab, by
      change u ≤ (b : ℝ)
      dsimp [u]
      exact min_le_right _ _⟩
  refine ⟨uI, hu_ab, ?_⟩
  -- The truncation parameter already lies in `I`, so `extend` agrees with the original path.
  simpa [Path.truncate, u, uI] using (γ.extend_extends' uI).symm

/-- If a closed parameter interval maps into one cover member, the corresponding truncated path has range in that member. -/
lemma truncate_subordinate_of_interval_subset
    {x y : X} (γ : Path x y) {O : ι → TopologicalSpace.Opens X} {i : ι} {a b : I}
    (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ (fun s : I ↦ γ s) ⁻¹' (O i : Set X)) :
    Set.range (γ.truncate a b) ⊆ O i := by
  intro z hz
  rcases truncate_range_subset_image_Icc (γ := γ) hab hz with ⟨s, hs, rfl⟩
  exact hsub hs

/-- Every path admits a finite strictly increasing subdivision whose truncated pieces lie in members of an open cover. -/
-- Proof sketch: pull back the cover `O` along `γ : I → X`, apply the canonical mathlib partition
-- lemma `exists_monotone_Icc_subset_open_cover_unitInterval`, and then discard repetitions at the
-- terminal value `1` to obtain strictly increasing break points. The subinterval-covering
-- conclusion for the pulled-back cover translates to the desired containment of each truncated
-- subpath by `Path.truncate_range`.
theorem path_subdivision_subordinate_to_open_cover
    (O : ι → TopologicalSpace.Opens X)
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → I,
      t 0 = 0 ∧
      t (Fin.last n) = 1 ∧
      StrictMono t ∧
      ∃ i : Fin n → ι,
        ∀ k : Fin n, Set.range (γ.truncate (t k.castSucc) (t k.succ)) ⊆ O (i k) := by
  classical
  let c : ι → Set I := fun i ↦ (fun s : I ↦ γ s) ⁻¹' (O i : Set X)
  have hc₁ : ∀ i, IsOpen (c i) := by
    -- Pull the cover back along the path to obtain an open cover of the unit interval.
    intro i
    exact (O i).isOpen.preimage γ.continuous
  have hc₂ : Set.univ ⊆ ⋃ i, c i := by
    -- Every point of the path lies in some member of the ambient open cover.
    intro s _
    obtain ⟨i, hi⟩ := hO.exists_mem (γ s)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨δ, δ_pos, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc₁ hc₂
  have hδ : 0 < δ / 2 := half_pos δ_pos
  let tNat : ℕ → I := Set.Icc.addNSMul zero_le_one (δ / 2)
  let n : ℕ := Nat.ceil (1 / (δ / 2))
  have hmono : Monotone tNat := by
    exact Set.Icc.monotone_addNSMul zero_le_one hδ.le
  have hsub :
      ∀ m, ∃ i, Set.Icc (tNat m) (tNat (m + 1)) ⊆ c i := by
    intro m
    obtain ⟨i, hi⟩ := hball (tNat m) trivial
    refine ⟨i, ?_⟩
    intro s hs
    exact hi ((Set.Icc.abs_sub_addNSMul_le zero_le_one hδ.le m hs).trans_lt (half_lt_self δ_pos))
  let t : Fin (n + 1) → I := fun k ↦ tNat k.1
  have ht0 : t 0 = 0 := by
    -- The canonical partition starts at the left endpoint of the interval.
    simpa [t, tNat] using (Set.Icc.addNSMul_zero (h := zero_le_one) (δ := δ / 2))
  have ht1 : t (Fin.last n) = 1 := by
    -- The ceiling choice of `n` forces the final breakpoint to reach the terminal value `1`.
    apply Subtype.ext
    have hn_div : (1 / (δ / 2) : ℝ) ≤ n := by
      simpa [n] using (Nat.le_ceil (1 / (δ / 2) : ℝ))
    have hn_reaches_one : (1 : ℝ) ≤ (n : ℕ) • (δ / 2) := by
      simpa [nsmul_eq_mul] using (div_le_iff₀ hδ).mp hn_div
    simpa [t, tNat, n, Set.Icc.addNSMul, zero_add] using
      (projIcc_eq_one (x := (n : ℕ) • (δ / 2))).2 hn_reaches_one
  have hstrict : StrictMono t := by
    -- Route correction: keep the concrete `addNSMul` witness so strictness is proved by trimming
    -- only the terminal repetitions, rather than by postprocessing an abstract monotone partition.
    simpa [t, tNat, n] using first_terminal_addNSMul_strictMono (δ := δ / 2) hδ
  have hpieces :
      ∀ k : Fin n, ∃ i, Set.range (γ.truncate (t k.castSucc) (t k.succ)) ⊆ O i := by
    intro k
    obtain ⟨i, hi⟩ := hsub k.1
    have hle : t k.castSucc ≤ t k.succ := by
      simpa [t, tNat] using hmono (Nat.le_succ k.1)
    -- The pullback-cover control on the interval translates directly to the truncated subpath.
    refine ⟨i, truncate_subordinate_of_interval_subset (γ := γ) hle ?_⟩
    simpa [t, tNat, c] using hi
  choose i hi using hpieces
  refine ⟨n, t, ht0, ht1, hstrict, i, ?_⟩
  -- The chosen cover labels witness the subordinate-cover property interval by interval.
  intro k
  exact hi k

/-- Every path admits a finite-cover-compatible monotone partition of the
unit interval, so each subpath lies entirely in a single member of the open cover. -/
theorem path_partition_subordinate_to_open_cover
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    ∃ t : ℕ → I, t 0 = 0 ∧
      Monotone t ∧
      (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n, ∃ i, Set.range (γ.subpath (t n) (t (n + 1))) ⊆ O i := by
  let c : ι → Set I := fun i ↦ (fun s : I ↦ γ s) ⁻¹' (O i : Set X)
  have hc₁ : ∀ i, IsOpen (c i) := by
    intro i
    exact (O i).isOpen.preimage γ.continuous
  have hc₂ : Set.univ ⊆ ⋃ i, c i := by
    intro s _
    obtain ⟨i, hi⟩ := hO.exists_mem (γ s)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  -- Pull the cover back along `γ` and apply the unit-interval subdivision theorem.
  obtain ⟨t, ht0, hmono, hstable, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  refine ⟨t, ht0, hmono, hstable, ?_⟩
  intro n
  obtain ⟨i, hi⟩ := hsub n
  refine ⟨i, ?_⟩
  -- The range description of `subpath` converts interval containment into cover containment.
  rw [Path.range_subpath_of_le γ (t n) (t (n + 1)) (hmono (Nat.le_succ n))]
  intro z hz
  rcases hz with ⟨s, hs, rfl⟩
  exact hi hs

/-- The eventually constant monotone partition supplied by the unit
interval cover lemma can be truncated at a stable value to obtain finite `Fin`-indexed
subdivision data for the path. -/
theorem path_subdivision_data_of_open_cover
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    {x y : X} (γ : Path x y) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → I,
      t 0 = 0 ∧
      t (Fin.last n) = 1 ∧
      Monotone t ∧
      ∃ u : Fin n → ι,
        ∀ k : Fin n, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O (u k) := by
  let c : ι → Set I := fun i ↦ (fun s : I ↦ γ s) ⁻¹' (O i : Set X)
  have hc₁ : ∀ i, IsOpen (c i) := by
    -- Pull the cover back along the path.
    intro i
    exact (O i).isOpen.preimage γ.continuous
  have hc₂ : Set.univ ⊆ ⋃ i, c i := by
    -- Every point of the path lies in some cover member because `O` covers `X`.
    intro s _
    obtain ⟨i, hi⟩ := hO.exists_mem (γ s)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht0, hmono, hstable, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  obtain ⟨n, hn⟩ := hstable
  have hmono_fin : Monotone (fun k : Fin (n + 1) ↦ t k.1) := by
    -- Restricting a monotone sequence along `Fin` preserves monotonicity.
    intro a b hab
    exact hmono hab
  have hsub_fin : ∀ k : Fin n, ∃ i, Set.range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ O i := by
    -- Convert interval containment in the pullback cover into range containment for the subpath.
    intro k
    obtain ⟨i, hi⟩ := hsub k.1
    refine ⟨i, ?_⟩
    rw [Path.range_subpath_of_le γ (t k.castSucc) (t k.succ) (hmono (Nat.le_succ k.1))]
    intro z hz
    rcases hz with ⟨s, hs, rfl⟩
    exact hi hs
  choose u hu using hsub_fin
  refine ⟨n, (fun k : Fin (n + 1) ↦ t k.1), ?_, ?_, hmono_fin, u, ?_⟩
  · simpa using ht0
  · simpa using hn n le_rfl
  · -- The finite labels inherit the subordinate-cover property piecewise.
    intro k
    simpa using hu k

/-- A continuous square in `X` admits a finite monotone grid whose
closed cells each land in a single member of the open cover. This is the finite 2-dimensional
subdivision used to compare homotopic paths cell by cell. -/
theorem square_subdivision_data_of_open_cover
    (O : ι → TopologicalSpace.Opens (TopCat.of X))
    (hO : TopologicalSpace.IsOpenCover O)
    (f : C(I × I, X)) :
    ∃ n : ℕ, ∃ t : Fin (n + 1) → I,
      t 0 = 0 ∧
      t (Fin.last n) = 1 ∧
      Monotone t ∧
      ∃ u : Fin n → Fin n → ι,
        ∀ k l : Fin n,
          Set.Icc (t k.castSucc) (t k.succ) ×ˢ Set.Icc (t l.castSucc) (t l.succ) ⊆
            f ⁻¹' (O (u k l) : Set X) := by
  let c : ι → Set (I × I) := fun i ↦ f ⁻¹' (O i : Set X)
  have hc₁ : ∀ i, IsOpen (c i) := by
    -- Pull the open cover back along the square map.
    intro i
    exact (O i).isOpen.preimage f.continuous
  have hc₂ : Set.univ ⊆ ⋃ i, c i := by
    -- Every point of the square lands in some cover member because `O` covers `X`.
    intro s _
    obtain ⟨i, hi⟩ := hO.exists_mem (f s)
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht0, hmono, hstable, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc₁ hc₂
  obtain ⟨n, hn⟩ := hstable
  have hmono_fin : Monotone (fun k : Fin (n + 1) ↦ t k.1) := by
    -- Restrict the monotone sequence to the finite initial segment ending at the stable value.
    intro a b hab
    exact hmono hab
  have hsub_fin :
      ∀ k l : Fin n,
        ∃ i,
          Set.Icc (t k.castSucc) (t k.succ) ×ˢ Set.Icc (t l.castSucc) (t l.succ) ⊆ c i := by
    -- The square subdivision theorem already provides a cover label for every grid cell.
    intro k l
    simpa using hsub k.1 l.1
  choose u hu using hsub_fin
  refine ⟨n, (fun k : Fin (n + 1) ↦ t k.1), ?_, ?_, hmono_fin, u, ?_⟩
  · simpa using ht0
  · simpa using hn n le_rfl
  · -- Each finite cell of the grid is subordinate to the chosen cover member.
    intro k l
    simpa [c] using hu k l

