/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic
public import ReasLib.Analysis.Convex.Cone.Polyhedral
public import ReasLib.Analysis.SetValuedOperator

/-!
# Convex processes

A convex process is a positively homogeneous, superadditive set-valued
map whose fiber at zero contains zero. Equivalently, its graph is a
convex cone containing the origin. The domain, range, and zero fiber
are cones, and the process maps convex sets to convex sets.

The graph also defines closedness and polyhedrality. The module gives
the inverse and graph closure, fiberwise scaling and Minkowski sum,
composition of processes, and the singleton-valued process associated
to a linear map.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

open scoped Pointwise

/-- A convex process from `ℝ^m` to `ℝ^n` is a set-valued mapping `A : u ↦ A u`
satisfying:

(a) `A (u₁ + u₂) ⊇ A u₁ + A u₂` for all `u₁, u₂`,

(b) `A (λ • u) = λ • A u` for all `u` and all `λ > 0`,

(c) `0 ∈ A 0`. -/
structure ConvexProcess (m n : ℕ) where
  /-- The underlying set-valued mapping `u ↦ A u`. -/
  toSetValued : (Fin m → ℝ) → Set (Fin n → ℝ)
  /-- (a) Superadditivity with respect to pointwise (Minkowski) addition of sets. -/
  map_add_superset :
    ∀ u₁ u₂, toSetValued u₁ + toSetValued u₂ ⊆ toSetValued (u₁ + u₂)
  /-- (b) Positive homogeneity with respect to pointwise scalar multiplication of sets. -/
  map_smul_pos :
    ∀ u (r : ℝ), 0 < r → toSetValued (r • u) = r • toSetValued u
  /-- (c) The origin is in the image of the origin. -/
  zero_mem : (0 : (Fin n → ℝ)) ∈ toSetValued (0 : (Fin m → ℝ))

/-- A set-valued mapping `A : X → Set Y` is a convex process if it is superadditive, positively
homogeneous (for positive scalars), and satisfies `0 ∈ A 0`. -/
def IsConvexProcessMap {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (A : X → Set Y) : Prop :=
  (∀ u₁ u₂, A u₁ + A u₂ ⊆ A (u₁ + u₂)) ∧
    (∀ u (r : ℝ), 0 < r → A (r • u) = r • A u) ∧
    ((0 : Y) ∈ A 0)

/-- The underlying map of a bundled convex process satisfies the three convex-process laws. -/
theorem ConvexProcess.isConvexProcessMap {m n : ℕ} (A : ConvexProcess m n) :
    IsConvexProcessMap A.toSetValued :=
  ⟨A.map_add_superset, A.map_smul_pos, A.zero_mem⟩

/-- Graph add closure follows from convex-process superadditivity. -/
lemma ConvexProcess.add_mem_graph {m n : ℕ}
    (cp : ConvexProcess m n) {p q : (Fin m → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ SetValuedOperator.graph cp.toSetValued) (hq : q ∈ SetValuedOperator.graph cp.toSetValued) :
    p + q ∈ SetValuedOperator.graph cp.toSetValued := by
  -- Convert graph membership into fiber membership and invoke the process superadditivity axiom.
  rcases p with ⟨u₁, x₁⟩
  rcases q with ⟨u₂, x₂⟩
  simp only [SetValuedOperator.graph] at hp hq ⊢
  have hsum : x₁ + x₂ ∈ cp.toSetValued u₁ + cp.toSetValued u₂ :=
    Set.mem_add.2 ⟨x₁, hp, x₂, hq, rfl⟩
  exact cp.map_add_superset u₁ u₂ hsum

/-- The graph of a convex process is closed under addition. -/
private lemma ConvexProcess.graphAddLaw {m n : ℕ}
    (cp : ConvexProcess m n) :
    ∀ ⦃p : (Fin m → ℝ) × (Fin n → ℝ)⦄, p ∈ SetValuedOperator.graph cp.toSetValued →
      ∀ ⦃q : (Fin m → ℝ) × (Fin n → ℝ)⦄, q ∈ SetValuedOperator.graph cp.toSetValued →
        p + q ∈ SetValuedOperator.graph cp.toSetValued := by
  -- Reorder the arguments so the lemma can be used directly as a `ConvexCone` field.
  intro p hp q hq
  exact ConvexProcess.add_mem_graph cp hp hq

/-- Graph positive-scale closure follows from convex-process
positive homogeneity. -/
lemma ConvexProcess.smul_mem_graph {m n : ℕ}
    (cp : ConvexProcess m n) {r : ℝ} (hr : 0 < r)
    {p : (Fin m → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ SetValuedOperator.graph cp.toSetValued) :
    r • p ∈ SetValuedOperator.graph cp.toSetValued := by
  -- Rewrite the scaled graph point componentwise and use positive homogeneity of the process.
  rcases p with ⟨u, x⟩
  simp only [SetValuedOperator.graph, Prod.smul_mk] at hp ⊢
  have hx : r • x ∈ r • cp.toSetValued u :=
    Set.mem_smul_set.2 ⟨x, hp, rfl⟩
  simpa [cp.map_smul_pos u r hr] using hx

/-- The graph of a convex process is closed under positive scaling. -/
private lemma ConvexProcess.graphSmulLaw {m n : ℕ}
    (cp : ConvexProcess m n) :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃p : (Fin m → ℝ) × (Fin n → ℝ)⦄,
      p ∈ SetValuedOperator.graph cp.toSetValued → r • p ∈ SetValuedOperator.graph cp.toSetValued := by
  -- Reorder the arguments so the lemma can be used directly as a `ConvexCone` field.
  intro r hr p hp
  exact ConvexProcess.smul_mem_graph cp hr hp

/-- A graph cone yields the convex-process superadditivity axiom. -/
private lemma ConvexProcess.add_subset_of_graphCone {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)))
    (hgraph : (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) = SetValuedOperator.graph A) :
    ∀ u₁ u₂, A u₁ + A u₂ ⊆ A (u₁ + u₂) := by
  intro u₁ u₂ x hx
  -- Lift both fiber witnesses to graph points and add them inside the cone.
  rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hx₁C : (u₁, x₁) ∈ C := by
    change (u₁, x₁) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    rw [hgraph]
    simpa [SetValuedOperator.graph] using hx₁
  have hx₂C : (u₂, x₂) ∈ C := by
    change (u₂, x₂) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    rw [hgraph]
    simpa [SetValuedOperator.graph] using hx₂
  have hsumC : (u₁, x₁) + (u₂, x₂) ∈ C := C.add_mem hx₁C hx₂C
  change ((u₁, x₁) + (u₂, x₂)) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) at hsumC
  rw [hgraph] at hsumC
  simpa [SetValuedOperator.graph] using hsumC

/-- A graph cone yields the convex-process positive-homogeneity
axiom. -/
private lemma ConvexProcess.smul_eq_of_graphCone {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)))
    (hgraph : (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) = SetValuedOperator.graph A) :
    ∀ u (r : ℝ), 0 < r → A (r • u) = r • A u := by
  intro u r hr
  ext x
  constructor
  · intro hx
    -- Descend along the cone by `r⁻¹` to recover a graph point over `u`.
    have hxC : (r • u, x) ∈ C := by
      change (r • u, x) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ)))
      rw [hgraph]
      simpa [SetValuedOperator.graph] using hx
    have hdescaled : (r⁻¹ : ℝ) • (r • u, x) ∈ C :=
      C.smul_mem (inv_pos.2 hr) hxC
    have hy : (r⁻¹ : ℝ) • x ∈ A u := by
      change (r⁻¹ : ℝ) • (r • u, x) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) at hdescaled
      rw [hgraph] at hdescaled
      simpa [SetValuedOperator.graph, Prod.smul_mk, smul_smul, hr.ne'] using hdescaled
    refine Set.mem_smul_set.2 ?_
    refine ⟨(r⁻¹ : ℝ) • x, hy, ?_⟩
    simp [smul_smul, hr.ne']
  · intro hx
    -- Scale the graph point `(u,y)` directly inside the cone for the reverse inclusion.
    rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
    have hyC : (u, y) ∈ C := by
      change (u, y) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ)))
      rw [hgraph]
      simpa [SetValuedOperator.graph] using hy
    have hscaled : r • (u, y) ∈ C := C.smul_mem hr hyC
    change r • (u, y) ∈ (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) at hscaled
    rw [hgraph] at hscaled
    simpa [SetValuedOperator.graph, Prod.smul_mk] using hscaled

/-- Origin membership in the graph is exactly `0 ∈ A 0`. -/
private lemma ConvexProcess.zero_mem_of_mem_graph {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (hzero : (0 : ((Fin m → ℝ) × (Fin n → ℝ))) ∈ SetValuedOperator.graph A) :
    (0 : Fin n → ℝ) ∈ A 0 := by
  -- Unpack graph membership at the origin.
  simpa [SetValuedOperator.graph] using hzero

/-- Package the graph of a convex process as a convex cone. -/
def ConvexProcess.graphCone {m n : ℕ}
    (cp : ConvexProcess m n) :
    ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)) :=
  { carrier := SetValuedOperator.graph cp.toSetValued
    smul_mem' := by exact ConvexProcess.graphSmulLaw cp
    add_mem' := by exact ConvexProcess.graphAddLaw cp }

/-- The carrier of the graph cone is the graph of the underlying mapping. -/
theorem ConvexProcess.coe_graphCone {m n : ℕ} (A : ConvexProcess m n) :
    (A.graphCone : Set _) = SetValuedOperator.graph A.toSetValued := rfl

/-- A cone containing the origin and having graph carrier determines a convex process. -/
def ConvexProcess.ofGraphCone {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)))
    (hgraph : (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) = SetValuedOperator.graph A)
    (hzero : (0 : ((Fin m → ℝ) × (Fin n → ℝ))) ∈ SetValuedOperator.graph A) : ConvexProcess m n where
  toSetValued := A
  map_add_superset := by exact ConvexProcess.add_subset_of_graphCone A C hgraph
  map_smul_pos := by exact ConvexProcess.smul_eq_of_graphCone A C hgraph
  zero_mem := by exact ConvexProcess.zero_mem_of_mem_graph A hzero

/-- The process reconstructed from a graph cone has the given fibers. -/
theorem ConvexProcess.ofGraphCone_toSetValued {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)))
    (hgraph : (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) = SetValuedOperator.graph A)
    (hzero : (0 : ((Fin m → ℝ) × (Fin n → ℝ))) ∈ SetValuedOperator.graph A) :
    (ConvexProcess.ofGraphCone A C hgraph hzero).toSetValued = A := rfl

/-- A graph cone together with origin membership reconstructs the
corresponding convex process. -/
lemma ConvexProcess.exists_of_graphCone {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ))
    (C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)))
    (hgraph : (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) = SetValuedOperator.graph A)
    (hzero : (0 : ((Fin m → ℝ) × (Fin n → ℝ))) ∈ SetValuedOperator.graph A) :
    ∃ cp : ConvexProcess m n, cp.toSetValued = A :=
  ⟨ConvexProcess.ofGraphCone A C hgraph hzero, rfl⟩

/-- A set-valued mapping `A : ℝ^m ⇉ ℝ^n` is a convex process if and only if its
graph is a convex cone in `ℝ^(m+n)` containing the origin. -/
theorem ConvexProcess.exists_iff_graph_cone {m n : ℕ}
    (A : (Fin m → ℝ) → Set (Fin n → ℝ)) :
    (∃ cp : ConvexProcess m n, cp.toSetValued = A) ↔
      ((∃ C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)), (C : Set _) = SetValuedOperator.graph A) ∧
        (0 : ((Fin m → ℝ) × (Fin n → ℝ))) ∈ SetValuedOperator.graph A) :=
  by
  constructor
  · rintro ⟨cp, rfl⟩
    -- Package the graph of a convex process as a convex cone using the dedicated helper object.
    let C := ConvexProcess.graphCone cp
    refine ⟨?_, ?_⟩
    · exact ⟨C, rfl⟩
    · -- The process axiom `0 ∈ A 0` is exactly origin membership in the graph.
      simpa [SetValuedOperator.graph] using cp.zero_mem
  · rintro ⟨⟨C, hgraph⟩, hzero⟩
    -- Recover the convex-process axioms from cone closure via the converse helper.
    exact ConvexProcess.exists_of_graphCone A C hgraph hzero

/-- The domain of a convex process `A`, defined as `{u | A u ≠ ∅}`. -/
def ConvexProcess.dom {m n : ℕ} (A : ConvexProcess m n) : Set (Fin m → ℝ) :=
  SetValuedOperator.dom A.toSetValued

/-- The range of a convex process `A`, defined as `⋃ u, A u`. -/
def ConvexProcess.range {m n : ℕ} (A : ConvexProcess m n) : Set (Fin n → ℝ) :=
  { y | ∃ u, y ∈ A.toSetValued u }

/-- The inverse set-valued mapping `A⁻¹` associated to a convex process `A`. -/
def ConvexProcess.inverseMap {m n : ℕ} (A : ConvexProcess m n) : (Fin n → ℝ) → Set (Fin m → ℝ) :=
  SetValuedOperator.inverse A.toSetValued

/-- A fiber of a convex process is closed under convex
combinations. -/
lemma ConvexProcess.combo_mem_fiber {m n : ℕ} (A : ConvexProcess m n)
    {u : Fin m → ℝ} {x₁ x₂ : Fin n → ℝ} {t : ℝ}
    (hx₁ : x₁ ∈ A.toSetValued u) (hx₂ : x₂ ∈ A.toSetValued u)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x₁ + (1 - t) • x₂ ∈ A.toSetValued u := by
  rcases ht with ⟨ht0, ht1⟩
  by_cases ht_zero : t = 0
  · -- At the left endpoint, the convex combination collapses to `x₂`.
    subst ht_zero
    simpa using hx₂
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (by simpa [eq_comm] using ht_zero)
    by_cases ht_one : t = 1
    · -- At the right endpoint, the convex combination collapses to `x₁`.
      subst ht_one
      simpa using hx₁
    · have h_one_sub_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
      -- Positive homogeneity moves each point into the correspondingly scaled fiber.
      have hx₁_scaled : t • x₁ ∈ A.toSetValued (t • u) := by
        have hx₁_mem : t • x₁ ∈ t • A.toSetValued u :=
          Set.mem_smul_set.2 ⟨x₁, hx₁, rfl⟩
        simpa [A.map_smul_pos u t ht_pos] using hx₁_mem
      have hx₂_scaled : (1 - t) • x₂ ∈ A.toSetValued ((1 - t) • u) := by
        have hx₂_mem : (1 - t) • x₂ ∈ (1 - t) • A.toSetValued u :=
          Set.mem_smul_set.2 ⟨x₂, hx₂, rfl⟩
        simpa [A.map_smul_pos u (1 - t) h_one_sub_pos] using hx₂_mem
      -- Superadditivity combines the two scaled fibers back into the original fiber.
      have hsum :
          t • x₁ + (1 - t) • x₂ ∈
            A.toSetValued (t • u) + A.toSetValued ((1 - t) • u) :=
        Set.mem_add.2 ⟨t • x₁, hx₁_scaled, (1 - t) • x₂, hx₂_scaled, rfl⟩
      have hmem :
          t • x₁ + (1 - t) • x₂ ∈
            A.toSetValued (t • u + (1 - t) • u) :=
        A.map_add_superset (t • u) ((1 - t) • u) hsum
      have hu : t • u + (1 - t) • u = u := by
        ext i
        change t * u i + (1 - t) * u i = u i
        ring
      simpa [hu] using hmem

/-- The zero fiber is closed under positive scaling. -/
lemma ConvexProcess.smul_mem_zeroFiber {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃y : Fin n → ℝ⦄, y ∈ A.toSetValued 0 →
      r • y ∈ A.toSetValued 0 := by
  intro r hr y hy
  -- Positive homogeneity at the origin identifies the zero fiber with its positive dilates.
  have hy_scaled : r • y ∈ r • A.toSetValued (0 : Fin m → ℝ) :=
    Set.mem_smul_set.2 ⟨y, hy, rfl⟩
  have hzero :
      A.toSetValued (0 : Fin m → ℝ) = r • A.toSetValued (0 : Fin m → ℝ) := by
    simpa [smul_zero] using A.map_smul_pos (0 : Fin m → ℝ) r hr
  rw [hzero]
  exact hy_scaled

/-- The zero fiber is closed under addition. -/
lemma ConvexProcess.add_mem_zeroFiber {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃y₁ : Fin n → ℝ⦄, y₁ ∈ A.toSetValued 0 → ∀ ⦃y₂ : Fin n → ℝ⦄, y₂ ∈ A.toSetValued 0 →
      y₁ + y₂ ∈ A.toSetValued 0 := by
  intro y₁ hy₁ y₂ hy₂
  -- Superadditivity at `u₁ = u₂ = 0` keeps sums inside the zero fiber.
  have hsum : y₁ + y₂ ∈ A.toSetValued (0 : Fin m → ℝ) + A.toSetValued 0 :=
    Set.mem_add.2 ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  simpa using A.map_add_superset (0 : Fin m → ℝ) 0 hsum

/-- The zero fiber is a convex cone and exactly the translation
invariant directions of the process. -/
lemma ConvexProcess.zeroFiber_cone_and_stability {m n : ℕ} (A : ConvexProcess m n) :
    ((∃ C : ConvexCone ℝ (Fin n → ℝ), (C : Set _) = A.toSetValued 0) ∧
      (0 : Fin n → ℝ) ∈ A.toSetValued 0) ∧
      A.toSetValued 0 =
        { y | ∀ u, A.toSetValued u + ({y} : Set (Fin n → ℝ)) ⊆ A.toSetValued u } := by
  let C : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := A.toSetValued 0
      smul_mem' := ConvexProcess.smul_mem_zeroFiber A
      add_mem' := ConvexProcess.add_mem_zeroFiber A }
  constructor
  · -- Package the cone witness together with the existing origin point.
    exact ⟨⟨C, rfl⟩, A.zero_mem⟩
  · -- The zero fiber is exactly the set of directions that preserve every fiber under translation.
    ext v
    constructor
    · intro hy
      change ∀ u, A.toSetValued u + ({v} : Set (Fin n → ℝ)) ⊆ A.toSetValued u
      intro u z hz
      rcases Set.mem_add.1 hz with ⟨x, hx, y', hy', rfl⟩
      have hy'_eq : y' = v := by simpa using hy'
      subst y'
      have hsum : x + v ∈ A.toSetValued u + A.toSetValued 0 :=
        Set.mem_add.2 ⟨x, hx, v, hy, rfl⟩
      have hmem : x + v ∈ A.toSetValued (u + 0) := A.map_add_superset u 0 hsum
      simpa using hmem
    · intro hy
      have hy_stable : ∀ u, A.toSetValued u + ({v} : Set (Fin n → ℝ)) ⊆ A.toSetValued u := by
        simpa using hy
      -- Apply the translation invariance at `u = 0` to the point `0 + v`.
      have hsum : (0 : Fin n → ℝ) + v ∈
          A.toSetValued (0 : Fin m → ℝ) + ({v} : Set (Fin n → ℝ)) :=
        Set.mem_add.2 ⟨0, A.zero_mem, v, by simp, by simp⟩
      have hmem : (0 : Fin n → ℝ) + v ∈ A.toSetValued (0 : Fin m → ℝ) := hy_stable 0 hsum
      simpa using hmem

/-- The domain is closed under positive scaling. -/
lemma ConvexProcess.smul_mem_dom {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃u : Fin m → ℝ⦄, u ∈ A.dom → r • u ∈ A.dom := by
  intro r hr u hu
  change (A.toSetValued (r • u)).Nonempty
  change (A.toSetValued u).Nonempty at hu
  rcases hu with ⟨x, hx⟩
  -- Scale a witness from `A u` into a witness for `A (r • u)`.
  have hx_scaled : r • x ∈ A.toSetValued (r • u) := by
    have hx_mem : r • x ∈ r • A.toSetValued u := Set.mem_smul_set.2 ⟨x, hx, rfl⟩
    simpa [A.map_smul_pos u r hr] using hx_mem
  exact ⟨r • x, hx_scaled⟩

/-- The domain is closed under addition. -/
lemma ConvexProcess.add_mem_dom {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃u₁ : Fin m → ℝ⦄, u₁ ∈ A.dom → ∀ ⦃u₂ : Fin m → ℝ⦄, u₂ ∈ A.dom →
      u₁ + u₂ ∈ A.dom := by
  intro u₁ hu₁ u₂ hu₂
  change (A.toSetValued (u₁ + u₂)).Nonempty
  change (A.toSetValued u₁).Nonempty at hu₁
  change (A.toSetValued u₂).Nonempty at hu₂
  rcases hu₁ with ⟨x₁, hx₁⟩
  rcases hu₂ with ⟨x₂, hx₂⟩
  -- Add witnesses from the two fibers and transport them along superadditivity.
  have hsum : x₁ + x₂ ∈ A.toSetValued u₁ + A.toSetValued u₂ :=
    Set.mem_add.2 ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  exact ⟨x₁ + x₂, A.map_add_superset u₁ u₂ hsum⟩

/-- The range is closed under positive scaling. -/
lemma ConvexProcess.smul_mem_range {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃r : ℝ⦄, 0 < r → ∀ ⦃y : Fin n → ℝ⦄, y ∈ A.range → r • y ∈ A.range := by
  intro r hr y hy
  rcases hy with ⟨u, hu⟩
  -- Scale both the domain witness and the range point simultaneously.
  refine ⟨r • u, ?_⟩
  have hy_scaled : r • y ∈ r • A.toSetValued u := Set.mem_smul_set.2 ⟨y, hu, rfl⟩
  simpa [A.map_smul_pos u r hr] using hy_scaled

/-- The range is closed under addition. -/
lemma ConvexProcess.add_mem_range {m n : ℕ} (A : ConvexProcess m n)
    :
    ∀ ⦃y₁ : Fin n → ℝ⦄, y₁ ∈ A.range → ∀ ⦃y₂ : Fin n → ℝ⦄, y₂ ∈ A.range →
      y₁ + y₂ ∈ A.range := by
  intro y₁ hy₁ y₂ hy₂
  rcases hy₁ with ⟨u₁, hu₁⟩
  rcases hy₂ with ⟨u₂, hu₂⟩
  -- Superadditivity combines range witnesses from two fibers into one witness over `u₁ + u₂`.
  refine ⟨u₁ + u₂, ?_⟩
  have hsum : y₁ + y₂ ∈ A.toSetValued u₁ + A.toSetValued u₂ :=
    Set.mem_add.2 ⟨y₁, hu₁, y₂, hu₂, rfl⟩
  exact A.map_add_superset u₁ u₂ hsum

/-- The domain and range are convex cones containing the origin. -/
lemma ConvexProcess.dom_range_cones {m n : ℕ} (A : ConvexProcess m n) :
    ((∃ C : ConvexCone ℝ (Fin m → ℝ), (C : Set _) = A.dom) ∧
      (0 : Fin m → ℝ) ∈ A.dom) ∧
      ((∃ C : ConvexCone ℝ (Fin n → ℝ), (C : Set _) = A.range) ∧
        (0 : Fin n → ℝ) ∈ A.range) := by
  let Cdom : ConvexCone ℝ (Fin m → ℝ) :=
    { carrier := A.dom
      smul_mem' := ConvexProcess.smul_mem_dom A
      add_mem' := ConvexProcess.add_mem_dom A }
  let Crange : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := A.range
      smul_mem' := ConvexProcess.smul_mem_range A
      add_mem' := ConvexProcess.add_mem_range A }
  constructor
  · -- The zero fiber already supplies a witness showing `0 ∈ dom A`.
    exact ⟨⟨Cdom, rfl⟩, ⟨0, A.zero_mem⟩⟩
  · -- The same origin point lies in the range with witness `u = 0`.
    exact ⟨⟨Crange, rfl⟩, ⟨0, A.zero_mem⟩⟩

/-- The origin belongs to the inverse process at the origin. -/
lemma ConvexProcess.zero_mem_inverseMap {m n : ℕ} (A : ConvexProcess m n) :
    (0 : Fin m → ℝ) ∈ A.inverseMap (0 : Fin n → ℝ) := by
  -- This is just the original process axiom `0 ∈ A 0`.
  change (0 : Fin n → ℝ) ∈ A.toSetValued (0 : Fin m → ℝ)
  exact A.zero_mem

/-- The inverse set-valued map is superadditive. -/
lemma ConvexProcess.inverseMap_add_superset {m n : ℕ} (A : ConvexProcess m n) :
    ∀ u₁ u₂, A.inverseMap u₁ + A.inverseMap u₂ ⊆ A.inverseMap (u₁ + u₂) := by
  intro u₁ u₂ v hv
  rcases Set.mem_add.1 hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  -- Unfold inverse membership and push the range witnesses through superadditivity.
  change u₁ + u₂ ∈ A.toSetValued (v₁ + v₂)
  change u₁ ∈ A.toSetValued v₁ at hv₁
  change u₂ ∈ A.toSetValued v₂ at hv₂
  have hsum : u₁ + u₂ ∈ A.toSetValued v₁ + A.toSetValued v₂ :=
    Set.mem_add.2 ⟨u₁, hv₁, u₂, hv₂, rfl⟩
  exact A.map_add_superset v₁ v₂ hsum

/-- The inverse set-valued map is positively homogeneous. -/
lemma ConvexProcess.inverseMap_smul_pos {m n : ℕ} (A : ConvexProcess m n) :
    ∀ u (r : ℝ), 0 < r → A.inverseMap (r • u) = r • A.inverseMap u := by
  intro u r hr
  ext v
  constructor
  · intro hv
    -- Descale the domain witness using positive homogeneity of the original process.
    change r • u ∈ A.toSetValued v at hv
    have hu_mem : u ∈ A.toSetValued (r⁻¹ • v) := by
      have hu_scaled : u ∈ r⁻¹ • A.toSetValued v := by
        refine Set.mem_smul_set.2 ?_
        exact ⟨r • u, hv, by simp [smul_smul, hr.ne']⟩
      simpa [ConvexProcess.inverseMap, ConvexProcess.dom, SetValuedOperator.inverse, A.map_smul_pos v r⁻¹ (inv_pos.2 hr)] using hu_scaled
    change v ∈ r • A.inverseMap u
    refine Set.mem_smul_set.2 ?_
    exact ⟨r⁻¹ • v, hu_mem, by simp [smul_smul, hr.ne']⟩
  · intro hv
    change v ∈ r • A.inverseMap u at hv
    rcases Set.mem_smul_set.1 hv with ⟨v', hv', rfl⟩
    change u ∈ A.toSetValued v' at hv'
    change r • u ∈ A.toSetValued (r • v')
    -- Scale the inverse witness back up inside the original process.
    have hu_scaled : r • u ∈ r • A.toSetValued v' := Set.mem_smul_set.2 ⟨u, hv', rfl⟩
    simpa [ConvexProcess.inverseMap, SetValuedOperator.inverse, A.map_smul_pos v' r hr] using hu_scaled

/-- The inverse mapping is a convex process and it swaps domain and
range. -/
lemma ConvexProcess.inverseMap_spec {m n : ℕ} (A : ConvexProcess m n) :
    (∃ Ainv : ConvexProcess n m, Ainv.toSetValued = A.inverseMap) ∧
      SetValuedOperator.dom A.inverseMap = A.range ∧
      SetValuedOperator.range A.inverseMap = A.dom := by
  let Ainv : ConvexProcess n m :=
    { toSetValued := A.inverseMap
      map_add_superset := ConvexProcess.inverseMap_add_superset A
      map_smul_pos := ConvexProcess.inverseMap_smul_pos A
      zero_mem := ConvexProcess.zero_mem_inverseMap A }
  refine ⟨⟨Ainv, rfl⟩, ?_, ?_⟩
  · change (SetValuedOperator.inverse A.toSetValued).dom = A.range
    rw [SetValuedOperator.dom_inverse]
    ext y
    exact SetValuedOperator.mem_range_iff _ y
  · exact SetValuedOperator.range_inverse A.toSetValued

/-- The inverse fiber at the origin is the shift-invariant set of
directions. -/
lemma ConvexProcess.inverseMap_zero_eq {m n : ℕ} (A : ConvexProcess m n) :
    A.inverseMap (0 : Fin n → ℝ) =
      { v | ∀ u, A.toSetValued u ⊆ A.toSetValued (u + v) } := by
  ext v
  constructor
  · intro hv
    change (0 : Fin n → ℝ) ∈ A.toSetValued v at hv
    change ∀ u, A.toSetValued u ⊆ A.toSetValued (u + v)
    intro u x hx
    -- Add the zero-fiber witness `0 ∈ A v` to an arbitrary point of `A u`.
    have hsum : x + 0 ∈ A.toSetValued u + A.toSetValued v :=
      Set.mem_add.2 ⟨x, hx, 0, hv, by simp⟩
    have hmem : x + 0 ∈ A.toSetValued (u + v) := A.map_add_superset u v hsum
    simpa using hmem
  · intro hv
    change ∀ u, A.toSetValued u ⊆ A.toSetValued (u + v) at hv
    change (0 : Fin n → ℝ) ∈ A.toSetValued v
    -- Evaluate the shift-invariance condition at the origin.
    have hmem : (0 : Fin n → ℝ) ∈ A.toSetValued ((0 : Fin m → ℝ) + v) := hv 0 A.zero_mem
    simpa using hmem

/-- Let `A : ℝ^m ⇉ ℝ^n` be a convex process. Then:

(i) `A u` is convex for every `u`.

(ii) `A 0` is a convex cone containing the origin, and
`A 0 = { y | A u + y ⊆ A u, ∀ u }`.

(iii) `dom A := { u | A u ≠ ∅ }` and `range A := ⋃ u, A u` are convex cones containing the origin.

(iv) `A⁻¹` is a convex process and `dom (A⁻¹) = range A`, `range (A⁻¹) = dom A`.

(v) `A⁻¹ 0 = { v | A (u + v) ⊇ A u, ∀ u }`. -/
theorem ConvexProcess.fiber_dom_range_inverse_spec {m n : ℕ} (A : ConvexProcess m n) :
    (∀ u, Convex ℝ (A.toSetValued u)) ∧
      ((∃ C : ConvexCone ℝ (Fin n → ℝ), (C : Set _) = A.toSetValued 0) ∧
        (0 : (Fin n → ℝ)) ∈ A.toSetValued 0 ∧
        A.toSetValued 0 =
          { y | ∀ u, A.toSetValued u + ({y} : Set (Fin n → ℝ)) ⊆ A.toSetValued u }) ∧
      ((∃ C : ConvexCone ℝ (Fin m → ℝ), (C : Set _) = A.dom) ∧
        (0 : (Fin m → ℝ)) ∈ A.dom ∧
        (∃ C : ConvexCone ℝ (Fin n → ℝ), (C : Set _) = A.range) ∧
        (0 : (Fin n → ℝ)) ∈ A.range) ∧
      ((∃ Ainv : ConvexProcess n m, Ainv.toSetValued = A.inverseMap) ∧
        SetValuedOperator.dom A.inverseMap = A.range ∧
        SetValuedOperator.range A.inverseMap = A.dom) ∧
      (A.inverseMap (0 : (Fin n → ℝ)) =
        { v | ∀ u, A.toSetValued u ⊆ A.toSetValued (u + v) }) :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    -- Convexity follows from the explicit fiber-combination lemma.
    rw [convex_iff_add_mem]
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have ha_le_one : a ≤ 1 := by linarith
    have hab' : 1 - a = b := by linarith
    simpa [hab'] using
      (ConvexProcess.combo_mem_fiber A (u := u) (x₁ := x₁) (x₂ := x₂)
        (t := a) hx₁ hx₂ ⟨ha, ha_le_one⟩)
  · -- Part (ii) is packaged in the dedicated zero-fiber helper.
    rcases ConvexProcess.zeroFiber_cone_and_stability A with
      ⟨⟨hcone, hzero⟩, hstable⟩
    exact ⟨hcone, hzero, hstable⟩
  · -- Part (iii) is packaged in the dedicated domain/range helper.
    rcases ConvexProcess.dom_range_cones A with
      ⟨⟨hdomCone, hdomZero⟩, hrange⟩
    rcases hrange with ⟨hrangeCone, hrangeZero⟩
    exact ⟨hdomCone, hdomZero, hrangeCone, hrangeZero⟩
  · -- Part (iv) is packaged in the dedicated inverse-process helper.
    exact ConvexProcess.inverseMap_spec A
  · -- Part (v) is the inverse-zero characterization helper.
    exact ConvexProcess.inverseMap_zero_eq A

/-- Boundedness forces the zero fiber of the process to collapse to the
singleton `{0}`. -/
lemma ConvexProcess.zeroFiber_eq_singleton_of_bounded {m n : ℕ} (A : ConvexProcess m n)
    (hA0 : Bornology.IsBounded (A.toSetValued (0 : Fin m → ℝ))) :
    A.toSetValued (0 : Fin m → ℝ) = ({0} : Set (Fin n → ℝ)) := by
  obtain ⟨R, hR⟩ := hA0.exists_norm_le
  have hR_nonneg : 0 ≤ R := by
    have : ‖(0 : Fin n → ℝ)‖ ≤ R := hR 0 A.zero_mem
    simpa using this
  ext y
  constructor
  · intro hy
    by_cases hy0 : y = 0
    · -- The zero vector is the only possible bounded cone direction.
      simpa [hy0]
    · have hy_norm_pos : 0 < ‖y‖ := by
        exact norm_pos_iff.2 hy0
      have hy_norm_ne : ‖y‖ ≠ 0 := ne_of_gt hy_norm_pos
      let r : ℝ := (R + 1) / ‖y‖
      have hr : 0 < r := by
        dsimp [r]
        exact div_pos (by linarith) hy_norm_pos
      -- Scale `y` along the cone and compare the resulting norm with the boundedness constant.
      have hscaled : r • y ∈ A.toSetValued (0 : Fin m → ℝ) :=
        A.smul_mem_zeroFiber hr hy
      have hbound : ‖r • y‖ ≤ R := hR (r • y) hscaled
      have hnorm : ‖r • y‖ = R + 1 := by
        calc
          ‖r • y‖ = |r| * ‖y‖ := norm_smul r y
          _ = r * ‖y‖ := by rw [abs_of_pos hr]
          _ = R + 1 := by
            dsimp [r]
            rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hy_norm_ne, mul_one]
      have : R + 1 ≤ R := by simpa [hnorm] using hbound
      linarith
  · intro hy
    have hy0 : y = 0 := by simpa using hy
    simpa [hy0] using A.zero_mem

/-- A full-domain convex process with singleton zero fiber has exactly one point in every fiber. -/
lemma ConvexProcess.existsUnique_mem_of_dom_univ {m n : ℕ}
    (A : ConvexProcess m n) (hdom : A.dom = Set.univ)
    (hzero : A.toSetValued (0 : Fin m → ℝ) = ({0} : Set (Fin n → ℝ))) :
    ∀ u, ∃! x : Fin n → ℝ, x ∈ A.toSetValued u := by
  intro u
  have hu_dom : u ∈ A.dom := by
    rw [hdom]
    simp
  change (A.toSetValued u).Nonempty at hu_dom
  rcases hu_dom with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro x₁ hx₁
  have hneg_dom : -u ∈ A.dom := by
    rw [hdom]
    simp
  change (A.toSetValued (-u)).Nonempty at hneg_dom
  rcases hneg_dom with ⟨y, hy⟩
  -- Translate both fiber points by the same element of `A (-u)` to land in the zero fiber.
  have hx_sum : x + y ∈ A.toSetValued (0 : Fin m → ℝ) := by
    have hsum : x + y ∈ A.toSetValued u + A.toSetValued (-u) :=
      Set.mem_add.2 ⟨x, hx, y, hy, rfl⟩
    have hmem : x + y ∈ A.toSetValued (u + -u) := A.map_add_superset u (-u) hsum
    simpa using hmem
  have hx₁_sum : x₁ + y ∈ A.toSetValued (0 : Fin m → ℝ) := by
    have hsum : x₁ + y ∈ A.toSetValued u + A.toSetValued (-u) :=
      Set.mem_add.2 ⟨x₁, hx₁, y, hy, rfl⟩
    have hmem : x₁ + y ∈ A.toSetValued (u + -u) := A.map_add_superset u (-u) hsum
    simpa using hmem
  have hx_eq_neg : x = -y := by
    have hx_zero : x + y = 0 := by
      have : x + y ∈ ({0} : Set (Fin n → ℝ)) := by simpa [hzero] using hx_sum
      simpa using this
    exact eq_neg_of_add_eq_zero_left hx_zero
  have hx₁_eq_neg : x₁ = -y := by
    have hx₁_zero : x₁ + y = 0 := by
      have : x₁ + y ∈ ({0} : Set (Fin n → ℝ)) := by simpa [hzero] using hx₁_sum
      simpa using this
    exact eq_neg_of_add_eq_zero_left hx₁_zero
  exact hx₁_eq_neg.trans hx_eq_neg.symm

/-- The chosen representative of each unique fiber exactly recovers that
fiber as a singleton. -/
private lemma ConvexProcess.fiber_eq_chosen_singleton {m n : ℕ}
    (A : ConvexProcess m n) (hex : ∀ u, ∃! x : Fin n → ℝ, x ∈ A.toSetValued u) :
    let g : (Fin m → ℝ) → (Fin n → ℝ) := fun u => Classical.choose (hex u)
    ∀ u, A.toSetValued u = ({g u} : Set (Fin n → ℝ)) := by
  classical
  intro g u
  ext x
  constructor
  · intro hx
    -- Uniqueness in the fiber identifies every point with the chosen representative.
    have hx_eq : x = g u := (Classical.choose_spec (hex u)).2 x hx
    simpa [hx_eq]
  · intro hx
    -- The chosen representative belongs to the fiber by construction.
    have hg_mem : g u ∈ A.toSetValued u := (Classical.choose_spec (hex u)).1
    have hx_eq : x = g u := by simpa using hx
    simpa [hx_eq] using hg_mem

/-- Once every fiber is a singleton, the chosen representative map is
additive and sends `0` to `0`. -/
private lemma ConvexProcess.singletonMap_add {m n : ℕ} (A : ConvexProcess m n)
    (g : (Fin m → ℝ) → (Fin n → ℝ))
    (hgset : ∀ u, A.toSetValued u = ({g u} : Set (Fin n → ℝ))) :
    g (0 : Fin m → ℝ) = 0 ∧ ∀ u₁ u₂, g (u₁ + u₂) = g u₁ + g u₂ := by
  have hg_zero : g (0 : Fin m → ℝ) = 0 := by
    -- The distinguished point in the zero fiber must be the origin.
    have hzero_mem : (0 : Fin n → ℝ) ∈ ({g (0 : Fin m → ℝ)} : Set (Fin n → ℝ)) := by
      simpa [hgset (0 : Fin m → ℝ)] using A.zero_mem
    have hzero_eq : (0 : Fin n → ℝ) = g (0 : Fin m → ℝ) := by
      simpa using hzero_mem
    exact hzero_eq.symm
  refine ⟨hg_zero, ?_⟩
  intro u₁ u₂
  -- Superadditivity puts the sum of the chosen fiber points into the singleton fiber over `u₁+u₂`.
  have hg₁ : g u₁ ∈ A.toSetValued u₁ := by
    simpa [hgset u₁] using (show g u₁ ∈ ({g u₁} : Set (Fin n → ℝ)) by simp)
  have hg₂ : g u₂ ∈ A.toSetValued u₂ := by
    simpa [hgset u₂] using (show g u₂ ∈ ({g u₂} : Set (Fin n → ℝ)) by simp)
  have hsum : g u₁ + g u₂ ∈ A.toSetValued u₁ + A.toSetValued u₂ :=
    Set.mem_add.2 ⟨g u₁, hg₁, g u₂, hg₂, rfl⟩
  have hmem : g u₁ + g u₂ ∈ A.toSetValued (u₁ + u₂) := A.map_add_superset u₁ u₂ hsum
  have hadd_eq : g u₁ + g u₂ = g (u₁ + u₂) := by
    simpa [hgset (u₁ + u₂)] using hmem
  exact hadd_eq.symm

/-- The chosen singleton representative is homogeneous for every real
scalar, not just positive scalars. -/
private lemma ConvexProcess.singletonMap_smul {m n : ℕ} (A : ConvexProcess m n)
    (g : (Fin m → ℝ) → (Fin n → ℝ))
    (hgset : ∀ u, A.toSetValued u = ({g u} : Set (Fin n → ℝ)))
    (hzero : g (0 : Fin m → ℝ) = 0)
    (hadd : ∀ u₁ u₂, g (u₁ + u₂) = g u₁ + g u₂) :
    ∀ (r : ℝ) (u : Fin m → ℝ), g (r • u) = r • g u := by
  have hsmul_pos : ∀ ⦃r : ℝ⦄, 0 < r → ∀ u, g (r • u) = r • g u := by
    intro r hr u
    -- Positive homogeneity of the process turns into equality because the target fiber is a singleton.
    have hg_mem : g u ∈ A.toSetValued u := by
      simpa [hgset u] using (show g u ∈ ({g u} : Set (Fin n → ℝ)) by simp)
    have hscaled : r • g u ∈ A.toSetValued (r • u) := by
      have hscaled_mem : r • g u ∈ r • A.toSetValued u := Set.mem_smul_set.2 ⟨g u, hg_mem, rfl⟩
      simpa [A.map_smul_pos u r hr] using hscaled_mem
    have hscaled_eq : r • g u = g (r • u) := by
      simpa [hgset (r • u)] using hscaled
    exact hscaled_eq.symm
  have hneg : ∀ u, g (-u) = -g u := by
    intro u
    -- Additivity at `(-u,u)` identifies the chosen point in `A (-u)` as the additive inverse.
    have hsum : g (-u) + g u = 0 := by
      have hsum' : g ((-u) + u) = g (-u) + g u := hadd (-u) u
      simpa [hzero] using hsum'.symm
    exact eq_neg_of_add_eq_zero_left hsum
  intro r u
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · -- Route correction: positive homogeneity only applies for `r > 0`, so the negative case is
    -- reduced to the positive case on `-r` together with `g (-u) = - g u`.
    have hneg_r : 0 < -r := by linarith
    calc
      g (r • u) = g ((-r) • (-u)) := by simp
      _ = (-r) • g (-u) := hsmul_pos hneg_r (-u)
      _ = r • g u := by rw [hneg u]; simp
  · -- At the zero scalar, the homogeneity statement is exactly `g 0 = 0`.
    simpa [hzero]
  · exact hsmul_pos hr u

/-- If `A` is a convex process from `ℝ^m` to `ℝ^n` such that `dom A = ℝ^m` and `A 0`
is bounded, then `A` is a linear transformation (i.e. it is single-valued and given by a linear
map). -/
theorem ConvexProcess.exists_linearMap_of_dom_univ_of_bounded_zero {m n : ℕ} (A : ConvexProcess m n)
    (hdom : A.dom = Set.univ) (hA0 : Bornology.IsBounded (A.toSetValued 0)) :
    ∃ f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ), ∀ u, A.toSetValued u = ({f u} : Set (Fin n → ℝ)) :=
  by
  classical
  -- First collapse the zero fiber using boundedness.
  have hzero :
      A.toSetValued (0 : Fin m → ℝ) = ({0} : Set (Fin n → ℝ)) :=
    ConvexProcess.zeroFiber_eq_singleton_of_bounded A hA0
  -- Then every fiber becomes a singleton because translating by a point of `A (-u)` lands in `A 0`.
  have hex :
      ∀ u, ∃! x : Fin n → ℝ, x ∈ A.toSetValued u :=
    ConvexProcess.existsUnique_mem_of_dom_univ A hdom hzero
  let g : (Fin m → ℝ) → (Fin n → ℝ) := fun u => Classical.choose (hex u)
  have hgset : ∀ u, A.toSetValued u = ({g u} : Set (Fin n → ℝ)) := by
    simpa [g] using ConvexProcess.fiber_eq_chosen_singleton A hex
  -- Finally, superadditivity and positive homogeneity force the chosen representative map to be linear.
  rcases ConvexProcess.singletonMap_add A g hgset with ⟨hg_zero, hg_add⟩
  have hg_smul : ∀ (r : ℝ) (u : Fin m → ℝ), g (r • u) = r • g u :=
    ConvexProcess.singletonMap_smul A g hgset hg_zero hg_add
  let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := {
    toFun := g
    map_add' := hg_add
    map_smul' := hg_smul
  }
  refine ⟨f, ?_⟩
  simpa [f] using hgset

/-- The lower fiber over a nonnegative input consists of the points below its linear image in componentwise order. All other fibers are empty. -/
def linearLowerSetValued {m n : ℕ} (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Fin m → ℝ) → Set (Fin n → ℝ) :=
  fun u => { x | 0 ≤ u ∧ x ≤ B u }

/-- The lower-set fibers are superadditive because both
the nonnegative orthant and the order bound are stable under addition. -/
private lemma linearLowerSetValued_add_superset {m n : ℕ}
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (u₁ u₂ : Fin m → ℝ) :
    linearLowerSetValued B u₁ + linearLowerSetValued B u₂ ⊆
      linearLowerSetValued B (u₁ + u₂) := by
  -- Unpack a Minkowski-sum witness and add the two coordinatewise bounds.
  intro x hx
  rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  refine ⟨add_nonneg hx₁.1 hx₂.1, ?_⟩
  simpa [linearLowerSetValued, LinearMap.map_add] using add_le_add hx₁.2 hx₂.2

/-- Positive homogeneity of the lower-set fibers follows by
scaling both the input nonnegativity condition and the upper bound `x ≤ B u`. -/
private lemma linearLowerSetValued_smul_pos {m n : ℕ}
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (u : Fin m → ℝ) (r : ℝ) (hr : 0 < r) :
    linearLowerSetValued B (r • u) = r • linearLowerSetValued B u := by
  -- Compare the two sets fiberwise and scale/descale each coordinate inequality.
  ext x
  constructor
  · intro hx
    refine Set.mem_smul_set.2 ?_
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · refine ⟨(fun i => nonneg_of_smul_nonneg_of_pos_left (show 0 ≤ r • u i from hx.1 i) hr), ?_⟩
      -- Descale the upper bound `x ≤ B (r • u)` back to `r⁻¹ • x ≤ B u`.
      intro i
      change r⁻¹ * x i ≤ B u i
      have hxi : x i ≤ B (r • u) i := hx.2 i
      have hscaled : r⁻¹ * x i ≤ r⁻¹ * B (r • u) i :=
        mul_le_mul_of_nonneg_left hxi (inv_nonneg.mpr hr.le)
      calc
        r⁻¹ * x i ≤ r⁻¹ * B (r • u) i := hscaled
        _ = B u i := by
          have hmap_i : B (r • u) i = r * B u i := by
            change B (r • u) i = (r • B u) i
            exact congrArg (fun z => z i) (B.map_smul r u)
          rw [hmap_i]
          field_simp [hr.ne']
    · -- The witness really rescales back to the original point `x`.
      ext i
      change r * (r⁻¹ * x i) = x i
      field_simp [hr.ne']
  · intro hx
    rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
    refine ⟨smul_nonneg hr.le hy.1, ?_⟩
    -- Scale the pointwise upper bound `y ≤ B u` and rewrite `B (r • u)`.
    intro i
    have hyi : y i ≤ B u i := hy.2 i
    have hscaled : r * y i ≤ r * B u i := by
      nlinarith
    have hmap_i : r * B u i = B (r • u) i := by
      change (r • B u) i = B (r • u) i
      exact (congrArg (fun z => z i) (B.map_smul r u)).symm
    exact hscaled.trans_eq hmap_i

/-- The inverse fiber is exactly the set of nonnegative
inputs whose image under `B` dominates the target point. -/
lemma linearLowerSetValued_inverse_apply {m n : ℕ}
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin n → ℝ) :
    SetValuedOperator.inverse (linearLowerSetValued B) x = { u | 0 ≤ u ∧ B u ≥ x } := by
  -- Unfolding the inverse leaves the same fiber condition, just written in reverse order.
  ext u
  rfl

/-- The origin belongs to the fiber over the origin because
both the nonnegativity and order constraints become reflexive after rewriting `B 0 = 0`. -/
lemma zero_mem_linearLowerSetValued {m n : ℕ}
    (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (0 : Fin n → ℝ) ∈ linearLowerSetValued B (0 : Fin m → ℝ) := by
  -- At the origin, the defining inequalities of the lower-set fiber are immediate.
  refine ⟨le_rfl, ?_⟩
  simp [LinearMap.map_zero]

/-- A linear map defines a convex process by taking lower sets over the nonnegative orthant. -/
def ConvexProcess.linearLower {m n : ℕ} (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ConvexProcess m n where
  toSetValued := linearLowerSetValued B
  map_add_superset := by exact linearLowerSetValued_add_superset B
  map_smul_pos := by exact linearLowerSetValued_smul_pos B
  zero_mem := zero_mem_linearLowerSetValued B

/-- The fibers of the linear lower process are the orthant-restricted lower sets. -/
theorem ConvexProcess.linearLower_toSetValued {m n : ℕ} (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (ConvexProcess.linearLower B).toSetValued = linearLowerSetValued B := rfl

/-- Let `B : ℝ^m →ₗ[ℝ] ℝ^n` be linear (with componentwise order). Define the
set-valued mapping `A` by `A u = {x | x ≤ B u}` for `u ≥ 0`, and `A u = ∅` otherwise. Then `A` is a
convex process, and its inverse satisfies `A⁻¹ x = {u | u ≥ 0 ∧ B u ≥ x}`. -/
theorem linearLowerSetValued_process_spec {m n : ℕ} (B : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (∃ cp : ConvexProcess m n, cp.toSetValued = linearLowerSetValued B) ∧
      ∀ x, SetValuedOperator.inverse (linearLowerSetValued B) x =
        { u | 0 ≤ u ∧ B u ≥ x } :=
  ⟨⟨ConvexProcess.linearLower B, rfl⟩, linearLowerSetValued_inverse_apply B⟩

/-- A convex process `A` is polyhedral if `graph A` is a polyhedral convex cone. -/
def ConvexProcess.IsPolyhedral {m n : ℕ} (A : ConvexProcess m n) : Prop :=
  ∃ C : ConvexCone ℝ ((Fin m → ℝ) × (Fin n → ℝ)),
    (C : Set _) = SetValuedOperator.graph A.toSetValued ∧ C.IsPolyhedral

/-- A convex process whose graph is the closure of the graph of `A` exists. -/
theorem ConvexProcess.exists_closureProcess {m n : ℕ} (A : ConvexProcess m n) :
    ∃ B : ConvexProcess m n,
      SetValuedOperator.graph B.toSetValued = closure (SetValuedOperator.graph A.toSetValued) :=
  by
  let Aclosure : (Fin m → ℝ) → Set (Fin n → ℝ) :=
    fun u => { x | (u, x) ∈ closure (SetValuedOperator.graph A.toSetValued) }
  have hgraph : (A.graphCone.closure : Set _) = SetValuedOperator.graph Aclosure :=
    ConvexCone.coe_closure A.graphCone
  have hzero : (0 : (Fin m → ℝ) × (Fin n → ℝ)) ∈ SetValuedOperator.graph Aclosure :=
    subset_closure (show (0 : (Fin m → ℝ) × (Fin n → ℝ)) ∈
      SetValuedOperator.graph A.toSetValued from A.zero_mem)
  exact ⟨ConvexProcess.ofGraphCone Aclosure A.graphCone.closure hgraph hzero, rfl⟩

/-- The closure of a convex process `A` is the convex process `cl A` whose graph
is `closure (graph A)`. -/
noncomputable def ConvexProcess.cl {m n : ℕ} (A : ConvexProcess m n) : ConvexProcess m n :=
  Classical.choose (ConvexProcess.exists_closureProcess A)

/-- The graph of the closure process is the closure of the original graph. -/
theorem ConvexProcess.graph_cl {m n : ℕ} (A : ConvexProcess m n) :
    SetValuedOperator.graph A.cl.toSetValued = closure (SetValuedOperator.graph A.toSetValued) :=
  Classical.choose_spec (ConvexProcess.exists_closureProcess A)

/-- A convex process `A` is closed if `cl A = A`. -/
def ConvexProcess.IsClosed {m n : ℕ} (A : ConvexProcess m n) : Prop :=
  A.cl = A

namespace ConvexProcess

/-- Graph equality determines the underlying set-valued mapping. -/
lemma toSetValued_eq_of_graph_eq {m n : ℕ} {A B : ConvexProcess m n}
    (hgraph : SetValuedOperator.graph A.toSetValued = SetValuedOperator.graph B.toSetValued) : A.toSetValued = B.toSetValued := by
  funext u
  ext x
  have hx := congrArg (fun S => (u, x) ∈ S) hgraph
  simpa [SetValuedOperator.graph] using hx

/-- Equality of underlying set-valued mappings identifies convex processes. -/
lemma ext_toSetValued {m n : ℕ} {A B : ConvexProcess m n}
    (h : A.toSetValued = B.toSetValued) : A = B := by
  cases A
  cases B
  cases h
  simp

/-- Graph equality identifies convex processes. -/
lemma eq_of_graph_eq {m n : ℕ} {A B : ConvexProcess m n}
    (hgraph : SetValuedOperator.graph A.toSetValued = SetValuedOperator.graph B.toSetValued) : A = B := by
  exact ext_toSetValued (toSetValued_eq_of_graph_eq hgraph)

/-- A convex process equals its closure exactly when its graph is closed. -/
theorem isClosed_graph_iff {m n : ℕ} (A : ConvexProcess m n) :
    _root_.IsClosed (SetValuedOperator.graph A.toSetValued) ↔ A.IsClosed := by
  constructor
  · intro h
    exact eq_of_graph_eq ((graph_cl A).trans h.closure_eq)
  · intro h
    change A.cl = A at h
    have hgraph := graph_cl A
    rw [h] at hgraph
    rw [hgraph]
    exact isClosed_closure

/-- The inverse convex process `A⁻¹` associated to a convex process `A`, viewed again as a convex
process. -/
def inverse {m n : ℕ} (A : ConvexProcess m n) : ConvexProcess n m where
  toSetValued := A.inverseMap
  map_add_superset := A.inverseMap_add_superset
  map_smul_pos := A.inverseMap_smul_pos
  zero_mem := A.zero_mem_inverseMap

/-- The fibers of the inverse process are given by the raw inverse mapping. -/
lemma inverse_toSetValued {m n : ℕ} (A : ConvexProcess m n) :
    (A.inverse).toSetValued = A.inverseMap :=
  rfl

/-- Existence of a convex process whose underlying set-valued mapping is the inverse mapping
`A⁻¹ y = {u | y ∈ A u}`. -/
theorem exists_inverse {m n : ℕ} (A : ConvexProcess m n) :
    ∃ B : ConvexProcess n m, B.toSetValued = A.inverseMap :=
  ⟨A.inverse, A.inverse_toSetValued⟩

/-- Scalar multiplication of a convex process at the level of its underlying set-valued map:
`(λA) u := λ • (A u)`. -/
def smulSetValued {m n : ℕ} (r : ℝ) (A : ConvexProcess m n) :
    (Fin m → ℝ) → Set (Fin n → ℝ) :=
  fun u => r • A.toSetValued u

/-- Minkowski sum of two convex processes at the level of their underlying set-valued maps:
`(A+B) u := A u + B u`. -/
def addSetValued {m n : ℕ} (A B : ConvexProcess m n) :
    (Fin m → ℝ) → Set (Fin n → ℝ) :=
  fun u => A.toSetValued u + B.toSetValued u

/-- Pointwise scalar multiplication distributes over Minkowski
sum of sets. -/
private lemma smul_minkowski_add {n : ℕ} (s : ℝ)
    (S T : Set (Fin n → ℝ)) :
    s • (S + T) = s • S + s • T := by
  -- Unpack membership in the scaled sum and distribute the scalar over the chosen decomposition.
  ext x
  constructor
  · intro hx
    rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
    rcases Set.mem_add.1 hy with ⟨u, hu, v, hv, rfl⟩
    exact Set.mem_add.2
      ⟨s • u, Set.mem_smul_set.2 ⟨u, hu, rfl⟩,
        s • v, Set.mem_smul_set.2 ⟨v, hv, rfl⟩, by rw [smul_add]⟩
  · intro hx
    rcases Set.mem_add.1 hx with ⟨u, hu, v, hv, hEq⟩
    rcases Set.mem_smul_set.1 hu with ⟨u', hu', rfl⟩
    rcases Set.mem_smul_set.1 hv with ⟨v', hv', rfl⟩
    refine Set.mem_smul_set.2 ?_
    refine ⟨u' + v', Set.mem_add.2 ?_, ?_⟩
    · exact ⟨u', hu', v', hv', rfl⟩
    · simpa [smul_add] using hEq

/-- Scale each fiber of a convex process by an arbitrary real scalar. -/
def smul {m n : ℕ}
    (A : ConvexProcess m n) (r : ℝ) : ConvexProcess m n := by
  have hAdd :
      ∀ u₁ u₂, smulSetValued r A u₁ + smulSetValued r A u₂ ⊆ smulSetValued r A (u₁ + u₂) := by
    intro u₁ u₂ x hx
    -- Decompose the two scaled witnesses and then reassemble them after using superadditivity of
    -- the original process.
    rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Set.mem_smul_set.1 hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Set.mem_smul_set.1 hx₂ with ⟨y₂, hy₂, rfl⟩
    refine Set.mem_smul_set.2 ?_
    refine ⟨y₁ + y₂, ?_, by rw [smul_add]⟩
    exact A.map_add_superset u₁ u₂ (Set.mem_add.2 ⟨y₁, hy₁, y₂, hy₂, rfl⟩)
  have hSmul :
      ∀ u (s : ℝ), 0 < s → smulSetValued r A (s • u) = s • smulSetValued r A u := by
    intro u s hs
    -- First rewrite the fiber over `s • u` using positive homogeneity of `A`, then commute the
    -- two scalar actions on the set by unpacking pointwise membership.
    rw [smulSetValued, A.map_smul_pos u s hs]
    ext x
    constructor
    · intro hx
      rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
      rcases Set.mem_smul_set.1 hy with ⟨z, hz, rfl⟩
      refine Set.mem_smul_set.2 ?_
      refine ⟨r • z, Set.mem_smul_set.2 ⟨z, hz, rfl⟩, ?_⟩
      rw [smul_smul, smul_smul, mul_comm]
    · intro hx
      rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
      rcases Set.mem_smul_set.1 hy with ⟨z, hz, rfl⟩
      refine Set.mem_smul_set.2 ?_
      refine ⟨s • z, Set.mem_smul_set.2 ⟨z, hz, rfl⟩, ?_⟩
      rw [smul_smul, smul_smul, mul_comm]
  have hZero : (0 : Fin n → ℝ) ∈ smulSetValued r A (0 : Fin m → ℝ) := by
    -- The origin remains in the zero fiber after scaling because `r • 0 = 0`.
    exact Set.mem_smul_set.2 ⟨0, A.zero_mem, by simp⟩
  exact {
    toSetValued := smulSetValued r A
    map_add_superset := hAdd
    map_smul_pos := hSmul
    zero_mem := hZero
  }

/-- The underlying map of the scaled process is given by fiberwise scalar multiplication. -/
theorem smul_toSetValued {m n : ℕ} (A : ConvexProcess m n) (r : ℝ) :
    (smul A r).toSetValued = smulSetValued r A := rfl

/-- Scaling every value set of a convex process again produces a
convex process. -/
lemma exists_smul {m n : ℕ}
    (A : ConvexProcess m n) (r : ℝ) :
    ∃ cp : ConvexProcess m n, cp.toSetValued = smulSetValued r A :=
  ⟨smul A r, rfl⟩

/-- Take the fiberwise Minkowski sum of two convex processes. -/
def add {m n : ℕ}
    (A B : ConvexProcess m n) : ConvexProcess m n := by
  have hAdd :
      ∀ u₁ u₂, addSetValued A B u₁ + addSetValued A B u₂ ⊆ addSetValued A B (u₁ + u₂) := by
    intro u₁ u₂ x hx
    -- Split the outer Minkowski sum, then split each inner Minkowski-sum witness and regroup the
    -- `A`-terms and `B`-terms separately.
    rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Set.mem_add.1 hx₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases Set.mem_add.1 hx₂ with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    have ha :
        a₁ + a₂ ∈ A.toSetValued (u₁ + u₂) := by
      exact A.map_add_superset u₁ u₂ (Set.mem_add.2 ⟨a₁, ha₁, a₂, ha₂, rfl⟩)
    have hb :
        b₁ + b₂ ∈ B.toSetValued (u₁ + u₂) := by
      exact B.map_add_superset u₁ u₂ (Set.mem_add.2 ⟨b₁, hb₁, b₂, hb₂, rfl⟩)
    refine Set.mem_add.2 ⟨a₁ + a₂, ha, b₁ + b₂, hb, ?_⟩
    abel
  have hSmul :
      ∀ u (s : ℝ), 0 < s → addSetValued A B (s • u) = s • addSetValued A B u := by
    intro u s hs
    -- Rewrite both fibers using positive homogeneity and then use distributivity of pointwise
    -- scalar multiplication over Minkowski sums.
    calc
      addSetValued A B (s • u)
          = s • A.toSetValued u + s • B.toSetValued u := by
              rw [addSetValued, A.map_smul_pos u s hs, B.map_smul_pos u s hs]
      _ = s • addSetValued A B u := by
            rw [addSetValued, smul_minkowski_add]
  have hZero : (0 : Fin n → ℝ) ∈ addSetValued A B (0 : Fin m → ℝ) := by
    -- Use the two zero-fiber witnesses and the canonical decomposition `0 = 0 + 0`.
    exact Set.mem_add.2 ⟨0, A.zero_mem, 0, B.zero_mem, by simp⟩
  exact {
    toSetValued := addSetValued A B
    map_add_superset := hAdd
    map_smul_pos := hSmul
    zero_mem := hZero
  }

/-- The underlying map of the summed process is given by fiberwise Minkowski addition. -/
theorem add_toSetValued {m n : ℕ} (A B : ConvexProcess m n) :
    (add A B).toSetValued = addSetValued A B := rfl

/-- Minkowski sum of the value sets of two convex processes again
produces a convex process. -/
lemma exists_add {m n : ℕ}
    (A B : ConvexProcess m n) :
    ∃ cp : ConvexProcess m n, cp.toSetValued = addSetValued A B :=
  ⟨add A B, rfl⟩

/-- The domain of the Minkowski sum of two convex processes is the
intersection of their domains. -/
lemma dom_addSetValued {m n : ℕ}
    (A B : ConvexProcess m n) :
    SetValuedOperator.dom (addSetValued A B) = A.dom ∩ B.dom := by
  -- A Minkowski sum fiber is nonempty exactly when both constituent fibers are nonempty.
  ext u
  constructor
  · intro hu
    change (addSetValued A B u).Nonempty at hu
    have hPair : (A.toSetValued u).Nonempty ∧ (B.toSetValued u).Nonempty := by
      rcases hu with ⟨x, hx⟩
      rcases Set.mem_add.1 hx with ⟨a, ha, b, hb, rfl⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simpa [ConvexProcess.dom, SetValuedOperator.mem_dom, Set.mem_inter_iff] using hPair
  · intro hu
    have hPair : (A.toSetValued u).Nonempty ∧ (B.toSetValued u).Nonempty := by
      simpa [ConvexProcess.dom, SetValuedOperator.mem_dom, Set.mem_inter_iff] using hu
    rcases hPair with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    change (addSetValued A B u).Nonempty
    exact ⟨a + b, Set.mem_add.2 ⟨a, ha, b, hb, rfl⟩⟩

/-- For `λ ∈ ℝ` define `(λA) u := λ • (A u)`. For convex processes `A, B`
define `(A+B) u := A u + B u` (Minkowski sum). Then `λA` and `A+B` are convex processes and
`dom (A+B) = dom A ∩ dom B`. -/
theorem smul_add_fiberwise_spec {m n : ℕ} (A B : ConvexProcess m n) (r : ℝ) :
    (∃ cp : ConvexProcess m n, cp.toSetValued = smulSetValued r A) ∧
      (∃ cp : ConvexProcess m n, cp.toSetValued = addSetValued A B) ∧
      SetValuedOperator.dom (addSetValued A B) = A.dom ∩ B.dom :=
  by
  -- Assemble the two convex-process witnesses and the domain identity from the dedicated helpers.
  refine ⟨exists_smul A r, ?_, ?_⟩
  · exact exists_add A B
  · exact dom_addSetValued A B

/-- The image of a set `C ⊆ ℝ^m` under a convex process `A : ℝ^m ⇉ ℝ^n`, defined as the union
`⋃ u ∈ C, A u`. -/
def image {m n : ℕ} (A : ConvexProcess m n) (C : Set (Fin m → ℝ)) : Set (Fin n → ℝ) :=
  SetValuedOperator.image A.toSetValued C

/-- Membership in `A.image C` is equivalent to exhibiting a base
point `u ∈ C` together with membership in the corresponding fiber `A u`. -/
lemma mem_image_iff {m n : ℕ} (A : ConvexProcess m n)
    (C : Set (Fin m → ℝ)) (x : Fin n → ℝ) :
    x ∈ A.image C ↔ ∃ u, u ∈ C ∧ x ∈ A.toSetValued u :=
  SetValuedOperator.mem_image A.toSetValued C x

/-- Convex combinations of points in two fibers land in the fiber
over the corresponding convex combination of the base points. -/
lemma combo_mem_fibers {m n : ℕ} (A : ConvexProcess m n)
    {u₁ u₂ : Fin m → ℝ} {x₁ x₂ : Fin n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ∈ A.toSetValued u₁) (hx₂ : x₂ ∈ A.toSetValued u₂) :
    a • x₁ + b • x₂ ∈ A.toSetValued (a • u₁ + b • u₂) := by
  by_cases ha_zero : a = 0
  · -- At the left endpoint, the convex combination reduces to the second fiber witness.
    have hb_one : b = 1 := by
      linarith
    simpa [ha_zero, hb_one] using hx₂
  · by_cases hb_zero : b = 0
    · -- At the right endpoint, the convex combination reduces to the first fiber witness.
      have ha_one : a = 1 := by
        linarith
      simpa [hb_zero, ha_one] using hx₁
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (by simpa [eq_comm] using ha_zero)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (by simpa [eq_comm] using hb_zero)
      -- Positive homogeneity moves each witness into the correspondingly scaled fiber.
      have hx₁_scaled : a • x₁ ∈ A.toSetValued (a • u₁) := by
        have hx₁_mem : a • x₁ ∈ a • A.toSetValued u₁ :=
          Set.mem_smul_set.2 ⟨x₁, hx₁, rfl⟩
        simpa [A.map_smul_pos u₁ a ha_pos] using hx₁_mem
      have hx₂_scaled : b • x₂ ∈ A.toSetValued (b • u₂) := by
        have hx₂_mem : b • x₂ ∈ b • A.toSetValued u₂ :=
          Set.mem_smul_set.2 ⟨x₂, hx₂, rfl⟩
        simpa [A.map_smul_pos u₂ b hb_pos] using hx₂_mem
      -- Superadditivity combines the two scaled fibers into the target fiber.
      have hsum :
          a • x₁ + b • x₂ ∈ A.toSetValued (a • u₁) + A.toSetValued (b • u₂) :=
        Set.mem_add.2 ⟨a • x₁, hx₁_scaled, b • x₂, hx₂_scaled, rfl⟩
      exact A.map_add_superset (a • u₁) (b • u₂) hsum

/-- If two points lie in the image `A C`, then every convex
combination of them also lies in `A C`. -/
private lemma combo_mem_image {m n : ℕ} (C : Set (Fin m → ℝ))
    (hC : Convex ℝ C) (A : ConvexProcess m n)
    {x₁ x₂ : Fin n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx₁ : x₁ ∈ A.image C) (hx₂ : x₂ ∈ A.image C) :
    a • x₁ + b • x₂ ∈ A.image C := by
  -- Unpack the two image witnesses into points of `C` and corresponding fiber memberships.
  rw [mem_image_iff] at hx₁ hx₂
  rcases hx₁ with ⟨u₁, hu₁, hx₁⟩
  rcases hx₂ with ⟨u₂, hu₂, hx₂⟩
  -- Convexity of `C` supplies the base point for the combined fiber.
  have hu_combo : a • u₁ + b • u₂ ∈ C := hC hu₁ hu₂ ha hb hab
  -- The convex-process axioms produce the corresponding fiber membership.
  have hx_combo :
      a • x₁ + b • x₂ ∈ A.toSetValued (a • u₁ + b • u₂) :=
    combo_mem_fibers A ha hb hab hx₁ hx₂
  -- Repackage the combined witness back into image-membership.
  rw [mem_image_iff]
  exact ⟨a • u₁ + b • u₂, hu_combo, hx_combo⟩

/-- Let `C ⊆ ℝ^m` be convex and `A` a convex process. Define
`A C := ⋃ u ∈ C, A u`. Then `A C` is convex. -/
theorem convex_image {m n : ℕ} (C : Set (Fin m → ℝ)) (hC : Convex ℝ C) (A : ConvexProcess m n) :
    Convex ℝ (A.image C) :=
  by
  -- Use the standard convexity criterion with two image points and coefficients summing to `1`.
  rw [convex_iff_add_mem]
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  -- The dedicated image-combination helper packages the witness extraction and fiber computation.
  exact combo_mem_image C hC A ha hb hab hx₁ hx₂

/-- The product of convex processes at the level of their underlying set-valued mappings:
`(B A) u := ⋃ x ∈ A u, B x`. -/
def compSetValued {m n p : ℕ} (B : ConvexProcess n p) (A : ConvexProcess m n) :
    (Fin m → ℝ) → Set (Fin p → ℝ) :=
  SetValuedOperator.comp B.toSetValued A.toSetValued

/-- Membership in the fiberwise composition is equivalent to the
existence of an intermediate point in the `A`-fiber whose `B`-fiber contains the output. -/
lemma mem_compSetValued_iff {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) (u : Fin m → ℝ) (z : Fin p → ℝ) :
    z ∈ compSetValued B A u ↔ ∃ x, x ∈ A.toSetValued u ∧ z ∈ B.toSetValued x :=
  SetValuedOperator.mem_comp B.toSetValued A.toSetValued u z

/-- The fiberwise composition of two convex processes is
superadditive. -/
private lemma compSetValued_add_superset {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) :
    ∀ u₁ u₂,
      compSetValued B A u₁ + compSetValued B A u₂ ⊆ compSetValued B A (u₁ + u₂) := by
  intro u₁ u₂ z hz
  -- Split the Minkowski-sum witness into points coming from the two composed fibers.
  rcases Set.mem_add.1 hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  rcases (mem_compSetValued_iff A B u₁ z₁).1 hz₁ with
    ⟨x₁, hx₁, hz₁B⟩
  rcases (mem_compSetValued_iff A B u₂ z₂).1 hz₂ with
    ⟨x₂, hx₂, hz₂B⟩
  -- Superadditivity of `A` produces the intermediate point over `u₁ + u₂`.
  have hxsum :
      x₁ + x₂ ∈ A.toSetValued (u₁ + u₂) := by
    have hxsum_mem : x₁ + x₂ ∈ A.toSetValued u₁ + A.toSetValued u₂ :=
      Set.mem_add.2 ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    exact A.map_add_superset u₁ u₂ hxsum_mem
  -- Superadditivity of `B` then combines the output witnesses over that intermediate point.
  have hzsum :
      z₁ + z₂ ∈ B.toSetValued (x₁ + x₂) := by
    have hzsum_mem : z₁ + z₂ ∈ B.toSetValued x₁ + B.toSetValued x₂ :=
      Set.mem_add.2 ⟨z₁, hz₁B, z₂, hz₂B, rfl⟩
    exact B.map_add_superset x₁ x₂ hzsum_mem
  exact (mem_compSetValued_iff A B (u₁ + u₂) (z₁ + z₂)).2
    ⟨x₁ + x₂, hxsum, hzsum⟩

/-- The fiberwise composition of two convex processes is
positively homogeneous. -/
private lemma compSetValued_smul_pos {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) :
    ∀ u (r : ℝ), 0 < r → compSetValued B A (r • u) = r • compSetValued B A u := by
  intro u r hr
  ext z
  constructor
  · intro hz
    -- First descale the intermediate point through `A`, then descale the output through `B`.
    rcases (mem_compSetValued_iff A B (r • u) z).1 hz with
      ⟨x, hx, hzB⟩
    have hxScaled : x ∈ r • A.toSetValued u := by
      simpa [A.map_smul_pos u r hr] using hx
    rcases Set.mem_smul_set.1 hxScaled with ⟨x', hx', rfl⟩
    have hzScaled : z ∈ r • B.toSetValued x' := by
      simpa [B.map_smul_pos x' r hr] using hzB
    rcases Set.mem_smul_set.1 hzScaled with ⟨z', hz', hz_eq⟩
    refine Set.mem_smul_set.2 ?_
    refine ⟨z', ?_, hz_eq⟩
    exact (mem_compSetValued_iff A B u z').2 ⟨x', hx', hz'⟩
  · intro hz
    -- Conversely, scale both the intermediate witness and the output witness back into the
    -- composed fiber over `r • u`.
    rcases Set.mem_smul_set.1 hz with ⟨z', hz', rfl⟩
    rcases (mem_compSetValued_iff A B u z').1 hz' with
      ⟨x', hx', hz'B⟩
    have hxScaled : r • x' ∈ A.toSetValued (r • u) := by
      have hxScaledMem : r • x' ∈ r • A.toSetValued u :=
        Set.mem_smul_set.2 ⟨x', hx', rfl⟩
      simpa [A.map_smul_pos u r hr] using hxScaledMem
    have hzScaled : r • z' ∈ B.toSetValued (r • x') := by
      have hzScaledMem : r • z' ∈ r • B.toSetValued x' :=
        Set.mem_smul_set.2 ⟨z', hz'B, rfl⟩
      simpa [B.map_smul_pos x' r hr] using hzScaledMem
    exact (mem_compSetValued_iff A B (r • u) (r • z')).2
      ⟨r • x', hxScaled, hzScaled⟩

/-- The origin belongs to the composed zero fiber. -/
private lemma zero_mem_compSetValued {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) :
    (0 : Fin p → ℝ) ∈ compSetValued B A (0 : Fin m → ℝ) := by
  -- Use the intermediate zero witness supplied by the two convex-process axioms.
  exact (mem_compSetValued_iff A B 0 0).2
    ⟨(0 : Fin n → ℝ), A.zero_mem, B.zero_mem⟩

/-- Membership in the composed inverse mapping is equivalent to
the existence of an intermediate point whose `B`-fiber contains `y` and whose `A`-fiber over `u`
contains that intermediate point. -/
private lemma mem_comp_inverseMap_iff {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) (y : Fin p → ℝ) (u : Fin m → ℝ) :
    u ∈ SetValuedOperator.comp A.inverseMap B.inverseMap y ↔
      ∃ x, y ∈ B.toSetValued x ∧ x ∈ A.toSetValued u := by
  -- Unfold the reversed composition and rewrite inverse-fiber membership as pointwise membership.
  simp [SetValuedOperator.comp, ConvexProcess.inverseMap, SetValuedOperator.inverse]

/-- Compose two convex processes by taking the union of the outer fibers over each inner fiber. -/
def comp {m n p : ℕ} (B : ConvexProcess n p) (A : ConvexProcess m n) :
    ConvexProcess m p where
  toSetValued := compSetValued B A
  map_add_superset := by exact compSetValued_add_superset A B
  map_smul_pos := by exact compSetValued_smul_pos A B
  zero_mem := by exact zero_mem_compSetValued A B

/-- The underlying map of the composite process is the composition of the underlying operators. -/
theorem comp_toSetValued {m n p : ℕ} (B : ConvexProcess n p) (A : ConvexProcess m n) :
    (B.comp A).toSetValued = compSetValued B A := rfl

/-- The fiberwise composition is realized by a convex process
with the expected underlying set-valued mapping. -/
lemma exists_comp {m n p : ℕ}
    (A : ConvexProcess m n) (B : ConvexProcess n p) :
    ∃ cp : ConvexProcess m p, cp.toSetValued = compSetValued B A :=
  ⟨B.comp A, rfl⟩

/-- Let `A : ℝ^m ⇉ ℝ^n` and `B : ℝ^n ⇉ ℝ^p` be convex processes. Define the
product `(B A)` by `(B A) u := ⋃ x ∈ A u, B x`. Then `B A` is a convex process and
`(B A)⁻¹ = A⁻¹ B⁻¹` (as set-valued mappings). -/
theorem comp_inverse_spec {m n p : ℕ} (A : ConvexProcess m n) (B : ConvexProcess n p) :
    (∃ cp : ConvexProcess m p, cp.toSetValued = compSetValued B A) ∧
      SetValuedOperator.inverse (compSetValued B A) = SetValuedOperator.comp A.inverseMap B.inverseMap :=
  ⟨exists_comp A B, SetValuedOperator.inverse_comp B.toSetValued A.toSetValued⟩

/-- The singleton-valued process attached to a linear map is
superadditive. -/
private lemma singletonLinear_add_superset {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∀ u₁ u₂,
      ({L u₁} : Set (Fin n → ℝ)) + ({L u₂} : Set (Fin n → ℝ)) ⊆
        ({L (u₁ + u₂)} : Set (Fin n → ℝ)) := by
  intro u₁ u₂ x hx
  rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  simp at hx₁ hx₂
  subst hx₁ hx₂
  simp [L.map_add]

/-- The singleton-valued process attached to a linear map is
positively homogeneous. -/
private lemma singletonLinear_smul_pos {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∀ u (r : ℝ), 0 < r →
      ({L (r • u)} : Set (Fin n → ℝ)) = r • ({L u} : Set (Fin n → ℝ)) := by
  intro u r hr
  ext x
  constructor
  · intro hx
    simp at hx
    subst hx
    exact Set.mem_smul_set.2 ⟨L u, by simp, by simp⟩
  · intro hx
    rcases Set.mem_smul_set.1 hx with ⟨y, hy, rfl⟩
    simp at hy
    subst hy
    simp

/-- The singleton-valued linear process sends `0` to `0`. -/
private lemma zero_mem_singletonLinear {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (0 : Fin n → ℝ) ∈ ({L (0 : Fin m → ℝ)} : Set (Fin n → ℝ)) := by
  simp

/-- Package a linear map as a singleton-valued convex process. -/
def ofLinearMap {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ConvexProcess m n :=
  { toSetValued := fun u => ({L u} : Set (Fin n → ℝ))
    map_add_superset := by exact singletonLinear_add_superset L
    map_smul_pos := by exact singletonLinear_smul_pos L
    zero_mem := by exact zero_mem_singletonLinear L }

/-- The singleton-valued linear process has the expected fibers. -/
lemma ofLinearMap_toSetValued {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (ofLinearMap L).toSetValued = fun u => ({L u} : Set (Fin n → ℝ)) := rfl

/-- Membership in a singleton-valued linear process is equivalent
to equality with the linear image. -/
lemma mem_ofLinearMap_iff {m n : ℕ}
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {u : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ (ofLinearMap L).toSetValued u ↔ x = L u := by
  -- Unfold the singleton fiber so membership becomes the defining equality.
  simp [ofLinearMap_toSetValued]

end ConvexProcess
