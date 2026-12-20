/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process
public import ReasLib.Analysis.Convex.Process.Order

/-!
# Distributivity for convex processes

For composition and pointwise Minkowski addition of convex processes, the graphs
satisfy `A (A₁ + A₂) ⊇ A A₁ + A A₂` and `(A₁ + A₂) A ⊆ A₁ A + A₂ A`.
Examples show that each inclusion can be strict. Convex processes on a fixed real
coordinate space also form a complete lattice under graph inclusion.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

@[expose] public section

open scoped Pointwise


namespace ConvexProcess

/-- The graph of `A (A₁ + A₂)` contains the graph of
`A A₁ + A A₂`. -/
lemma comp_add_graph_superset {n : ℕ}
    (A A₁ A₂ : ConvexProcess n n) :
    SetValuedOperator.graph (SetValuedOperator.comp A.toSetValued (addSetValued A₁ A₂)) ⊇
      SetValuedOperator.graph (fun u =>
        SetValuedOperator.comp A.toSetValued A₁.toSetValued u +
          SetValuedOperator.comp A.toSetValued A₂.toSetValued u) := by
  intro p hp
  rcases p with ⟨u, z⟩
  -- Unpack graph membership on the right-hand side into a Minkowski-sum witness in the two
  -- composite fibers.
  have hp' :
      z ∈ SetValuedOperator.comp A.toSetValued A₁.toSetValued u +
        SetValuedOperator.comp A.toSetValued A₂.toSetValued u := by
    simpa [SetValuedOperator.graph] using hp
  rcases Set.mem_add.1 hp' with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  -- Each composite membership supplies an intermediate point in the corresponding input fiber.
  rcases (show ∃ x₁, x₁ ∈ A₁.toSetValued u ∧ z₁ ∈ A.toSetValued x₁ by
    simpa [SetValuedOperator.comp] using hz₁) with ⟨x₁, hx₁, hz₁A⟩
  rcases (show ∃ x₂, x₂ ∈ A₂.toSetValued u ∧ z₂ ∈ A.toSetValued x₂ by
    simpa [SetValuedOperator.comp] using hz₂) with ⟨x₂, hx₂, hz₂A⟩
  have hxsum : x₁ + x₂ ∈ addSetValued A₁ A₂ u :=
    Set.mem_add.2 ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  have hzsum : z₁ + z₂ ∈ A.toSetValued (x₁ + x₂) := by
    exact A.map_add_superset x₁ x₂ (Set.mem_add.2 ⟨z₁, hz₁A, z₂, hz₂A, rfl⟩)
  simpa [SetValuedOperator.graph, SetValuedOperator.comp] using ⟨x₁ + x₂, hxsum, hzsum⟩

/-- The graph of `(A₁ + A₂) A` is contained in the graph of
`A₁ A + A₂ A`. -/
lemma add_comp_graph_subset {n : ℕ}
    (A A₁ A₂ : ConvexProcess n n) :
    SetValuedOperator.graph (SetValuedOperator.comp (addSetValued A₁ A₂) A.toSetValued) ⊆
      SetValuedOperator.graph (fun u =>
        SetValuedOperator.comp A₁.toSetValued A.toSetValued u +
          SetValuedOperator.comp A₂.toSetValued A.toSetValued u) := by
  intro p hp
  rcases p with ⟨u, z⟩
  -- Unpack the composite graph membership to a shared intermediate point `x ∈ A u`.
  have hp' : z ∈ SetValuedOperator.comp (addSetValued A₁ A₂) A.toSetValued u := by
    simpa [SetValuedOperator.graph] using hp
  rcases (show ∃ x, x ∈ A.toSetValued u ∧ z ∈ addSetValued A₁ A₂ x by
    simpa [SetValuedOperator.comp] using hp') with ⟨x, hxA, hz⟩
  rcases Set.mem_add.1 hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  -- Reuse the same intermediate point for both summands in the target Minkowski sum.
  have hz₁Comp : z₁ ∈ SetValuedOperator.comp A₁.toSetValued A.toSetValued u := by
    change z₁ ∈ ⋃ y ∈ A.toSetValued u, A₁.toSetValued y
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxA, hz₁⟩⟩
  have hz₂Comp : z₂ ∈ SetValuedOperator.comp A₂.toSetValued A.toSetValued u := by
    change z₂ ∈ ⋃ y ∈ A.toSetValued u, A₂.toSetValued y
    exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hxA, hz₂⟩⟩
  simpa [SetValuedOperator.graph] using Set.mem_add.2 ⟨z₁, hz₁Comp, z₂, hz₂Comp, rfl⟩

/-- A singleton-valued linear process and its negative add
fiberwise to the zero singleton. -/
private lemma add_ofLinearMap_neg_apply {n : ℕ}
    (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (u : Fin n → ℝ) :
    addSetValued (ofLinearMap L)
      (ofLinearMap (-L)) u =
        ({0} : Set (Fin n → ℝ)) := by
  ext x
  constructor
  · intro hx
    -- The two singleton fibers force the Minkowski-sum decomposition to be `L u + (-L) u`.
    rcases Set.mem_add.1 hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hx₁' := (mem_ofLinearMap_iff L).1 hx₁
    have hx₂' := (mem_ofLinearMap_iff (-L)).1 hx₂
    subst hx₁' hx₂'
    simp
  · intro hx
    -- Conversely, the unique points in the two singleton fibers add back to the zero vector.
    have hx0 : x = 0 := by
      simpa using hx
    subst hx0
    exact Set.mem_add.2 ⟨L u,
      (mem_ofLinearMap_iff L).2 rfl,
      (-L) u,
      (mem_ofLinearMap_iff (-L)).2 rfl,
      by simp⟩

/-- In the one-dimensional identity lower process, membership in the fiber over `u`
requires `0 ≤ u` and `x ≤ u`. -/
private lemma linearLower_id_fiber_iff
    {A : ConvexProcess 1 1}
    (hA : A.toSetValued =
      linearLowerSetValued (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)))
    {u x : Fin 1 → ℝ} :
    x ∈ A.toSetValued u ↔ 0 ≤ u ∧ x ≤ u := by
  simp [hA, linearLowerSetValued]

/-- Composition by a convex process on the left can strictly contain the sum of the
separate compositions, in graph order. -/
private lemma exists_ne_comp_add_graph :
    ∃ (n : ℕ) (A A₁ A₂ : ConvexProcess n n),
      SetValuedOperator.graph (SetValuedOperator.comp A.toSetValued (addSetValued A₁ A₂)) ≠
        SetValuedOperator.graph (fun u =>
          SetValuedOperator.comp A.toSetValued A₁.toSetValued u +
            SetValuedOperator.comp A.toSetValued A₂.toSetValued u) := by
  let L : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.id
  let A := ConvexProcess.linearLower L
  have hA : A.toSetValued = linearLowerSetValued L :=
    ConvexProcess.linearLower_toSetValued L
  let I : ConvexProcess 1 1 := ofLinearMap (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
  let N : ConvexProcess 1 1 := ofLinearMap (-LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
  let u1 : Fin 1 → ℝ := fun _ => 1
  refine ⟨1, A, I, N, ?_⟩
  intro hEq
  have hMid : (0 : Fin 1 → ℝ) ∈ addSetValued I N u1 := by
    -- The identity fiber and its negative cancel to the zero singleton.
    have hzeroFiber :
        addSetValued I N u1 = ({0} : Set (Fin 1 → ℝ)) := by
      simpa [I, N] using
        add_ofLinearMap_neg_apply
          (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) u1
    rw [hzeroFiber]
    simp
  have hZeroA : (0 : Fin 1 → ℝ) ∈ A.toSetValued (0 : Fin 1 → ℝ) := by
    rw [hA]
    exact zero_mem_linearLowerSetValued L
  have hLeft : (u1, (0 : Fin 1 → ℝ)) ∈
      SetValuedOperator.graph (SetValuedOperator.comp A.toSetValued (addSetValued I N)) := by
    change (0 : Fin 1 → ℝ) ∈ ⋃ y ∈ addSetValued I N u1, A.toSetValued y
    refine Set.mem_iUnion.2 ?_
    refine ⟨(0 : Fin 1 → ℝ), Set.mem_iUnion.2 ?_⟩
    exact ⟨hMid, hZeroA⟩
  have hRightNot : (u1, (0 : Fin 1 → ℝ)) ∉
      SetValuedOperator.graph (fun u =>
        SetValuedOperator.comp A.toSetValued I.toSetValued u +
          SetValuedOperator.comp A.toSetValued N.toSetValued u) := by
    intro hp
    change (0 : Fin 1 → ℝ) ∈ SetValuedOperator.comp A.toSetValued I.toSetValued u1 +
      SetValuedOperator.comp A.toSetValued N.toSetValued u1 at hp
    rcases Set.mem_add.1 hp with ⟨z₁, hz₁, z₂, hz₂, _⟩
    rcases (show ∃ x₁, x₁ ∈ I.toSetValued u1 ∧ z₁ ∈ A.toSetValued x₁ by
      simpa [SetValuedOperator.comp] using hz₁) with ⟨x₁, hx₁, hz₁A⟩
    rcases (show ∃ x₂, x₂ ∈ N.toSetValued u1 ∧ z₂ ∈ A.toSetValued x₂ by
      simpa [SetValuedOperator.comp] using hz₂) with ⟨x₂, hx₂, hz₂A⟩
    -- Convert the singleton-process memberships into explicit formulas for the two intermediates.
    have hx₁_mem :
        x₁ ∈ (ofLinearMap
          (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).toSetValued u1 := by
      simpa [I] using hx₁
    have hx₂_mem :
        x₂ ∈ (ofLinearMap
          (-LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).toSetValued u1 := by
      simpa [N] using hx₂
    have hx₁' : x₁ = u1 := by
      simpa using
        (mem_ofLinearMap_iff
          (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).1 hx₁_mem
    have hx₂' : x₂ = -u1 := by
      simpa using
        (mem_ofLinearMap_iff
          (-LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).1 hx₂_mem
    subst hx₁' hx₂'
    -- The second summand would have to lie in an empty fiber over a negative input.
    have hz₂_nonneg : 0 ≤ (-u1 : Fin 1 → ℝ) := by
      exact (linearLower_id_fiber_iff hA).1 hz₂A |>.1
    have hcoord := hz₂_nonneg 0
    norm_num [u1] at hcoord
  exact hRightNot (hEq ▸ hLeft)

/-- Composition on the right can make the graph of the sum strictly smaller than
the sum of the separate compositions. -/
private lemma exists_ne_add_comp_graph :
    ∃ (n : ℕ) (A A₁ A₂ : ConvexProcess n n),
      SetValuedOperator.graph (SetValuedOperator.comp (addSetValued A₁ A₂) A.toSetValued) ≠
        SetValuedOperator.graph (fun u =>
          SetValuedOperator.comp A₁.toSetValued A.toSetValued u +
            SetValuedOperator.comp A₂.toSetValued A.toSetValued u) := by
  let L : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := LinearMap.id
  let A := ConvexProcess.linearLower L
  have hA : A.toSetValued = linearLowerSetValued L :=
    ConvexProcess.linearLower_toSetValued L
  let I : ConvexProcess 1 1 := ofLinearMap (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
  let N : ConvexProcess 1 1 := ofLinearMap (-LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
  let u1 : Fin 1 → ℝ := fun _ => 1
  refine ⟨1, A, I, N, ?_⟩
  intro hEq
  have hu1_nonneg : 0 ≤ u1 := by
    exact fun i => by
      fin_cases i
      norm_num [u1]
  have hOneMem : (1 : Fin 1 → ℝ) ∈ A.toSetValued u1 := by
    -- For the identity lower-set process, `1 ∈ A 1` is the tautological order bound `1 ≤ 1`.
    exact (linearLower_id_fiber_iff hA).2 ⟨hu1_nonneg, by
      exact fun i => by
        fin_cases i
        norm_num [u1]⟩
  have hZeroMem : (0 : Fin 1 → ℝ) ∈ A.toSetValued u1 := by
    -- The zero vector also lies below `u1`, so it belongs to the same fiber.
    exact (linearLower_id_fiber_iff hA).2 ⟨hu1_nonneg, by
      exact fun i => by
        fin_cases i
        norm_num [u1]⟩
  have hI : (1 : Fin 1 → ℝ) ∈ SetValuedOperator.comp I.toSetValued A.toSetValued u1 := by
    change (1 : Fin 1 → ℝ) ∈ ⋃ y ∈ A.toSetValued u1, I.toSetValued y
    refine Set.mem_iUnion.2 ?_
    refine ⟨(1 : Fin 1 → ℝ), Set.mem_iUnion.2 ?_⟩
    exact ⟨hOneMem, by simp [I, ofLinearMap_toSetValued]⟩
  have hN : (0 : Fin 1 → ℝ) ∈ SetValuedOperator.comp N.toSetValued A.toSetValued u1 := by
    change (0 : Fin 1 → ℝ) ∈ ⋃ y ∈ A.toSetValued u1, N.toSetValued y
    refine Set.mem_iUnion.2 ?_
    refine ⟨(0 : Fin 1 → ℝ), Set.mem_iUnion.2 ?_⟩
    exact ⟨hZeroMem, by simp [N, ofLinearMap_toSetValued]⟩
  have hRight : (u1, (1 : Fin 1 → ℝ)) ∈
      SetValuedOperator.graph (fun u =>
        SetValuedOperator.comp I.toSetValued A.toSetValued u +
          SetValuedOperator.comp N.toSetValued A.toSetValued u) := by
    change (1 : Fin 1 → ℝ) ∈ SetValuedOperator.comp I.toSetValued A.toSetValued u1 +
      SetValuedOperator.comp N.toSetValued A.toSetValued u1
    exact Set.mem_add.2 ⟨1, hI, 0, hN, by
      ext i
      fin_cases i
      simp⟩
  have hLeftNot : (u1, (1 : Fin 1 → ℝ)) ∉
      SetValuedOperator.graph (SetValuedOperator.comp (addSetValued I N) A.toSetValued) := by
    intro hp
    change (1 : Fin 1 → ℝ) ∈ SetValuedOperator.comp (addSetValued I N) A.toSetValued u1 at hp
    rcases (show ∃ x, x ∈ A.toSetValued u1 ∧ (1 : Fin 1 → ℝ) ∈ addSetValued I N x by
      simpa [SetValuedOperator.comp] using hp) with ⟨x, hxA, hp⟩
    have hzeroFiber :
        addSetValued I N x = ({0} : Set (Fin 1 → ℝ)) := by
      simpa [I, N] using
        add_ofLinearMap_neg_apply
          (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) x
    -- Every fiber of `I + (-I)` is `{0}`, so it cannot contain the vector `1`.
    rw [hzeroFiber] at hp
    simp at hp
  exact hLeftNot (hEq.symm ▸ hRight)

/-- Distributive laws need not hold for convex processes, but one always has
the inclusions (in the sense of graphs)

`A (A₁ + A₂) ⊇ A A₁ + A A₂` and `(A₁ + A₂) A ⊆ A₁ A + A₂ A`.

Moreover, the family of convex processes from `ℝ^n` to itself is a complete lattice under
inclusion (of graphs). -/
theorem distributivity_and_graph_lattice :
    (∃ (n : ℕ) (A A₁ A₂ : ConvexProcess n n),
        SetValuedOperator.graph (SetValuedOperator.comp A.toSetValued (addSetValued A₁ A₂)) ≠
          SetValuedOperator.graph (fun u =>
            SetValuedOperator.comp A.toSetValued A₁.toSetValued u +
              SetValuedOperator.comp A.toSetValued A₂.toSetValued u)) ∧
      (∃ (n : ℕ) (A A₁ A₂ : ConvexProcess n n),
        SetValuedOperator.graph (SetValuedOperator.comp (addSetValued A₁ A₂) A.toSetValued) ≠
          SetValuedOperator.graph (fun u =>
            SetValuedOperator.comp A₁.toSetValued A.toSetValued u +
              SetValuedOperator.comp A₂.toSetValued A.toSetValued u)) ∧
      (∀ {n : ℕ} (A A₁ A₂ : ConvexProcess n n),
          SetValuedOperator.graph (SetValuedOperator.comp A.toSetValued (addSetValued A₁ A₂)) ⊇
            SetValuedOperator.graph (fun u =>
              SetValuedOperator.comp A.toSetValued A₁.toSetValued u +
                SetValuedOperator.comp A.toSetValued A₂.toSetValued u)) ∧
      (∀ {n : ℕ} (A A₁ A₂ : ConvexProcess n n),
          SetValuedOperator.graph (SetValuedOperator.comp (addSetValued A₁ A₂) A.toSetValued) ⊆
            SetValuedOperator.graph (fun u =>
              SetValuedOperator.comp A₁.toSetValued A.toSetValued u +
                SetValuedOperator.comp A₂.toSetValued A.toSetValued u)) ∧
      (∀ n : ℕ,
        ∃ inst : CompleteLattice (ConvexProcess n n),
          ∀ B C, inst.le B C ↔ SetValuedOperator.graph B.toSetValued ⊆ SetValuedOperator.graph C.toSetValued) :=
  by
  -- Assemble the proposition from the explicit strict counterexamples, the two universal graph
  -- inclusions, and the transferred complete-lattice structure.
  refine ⟨exists_ne_comp_add_graph,
    exists_ne_add_comp_graph,
    comp_add_graph_superset,
    add_comp_graph_subset,
    exists_graphCompleteLattice⟩

end ConvexProcess
