/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.Congruence
public import ReasLib.Optimization.LinearProgramming.ShortestPath

/-!
# Shortest paths for rational congruence systems

In the staged residue graph, a vertex records the residue contributed by the
variables chosen so far. A step chooses a bounded representative for the next
variable and adds its contribution to the residue and to the objective.
A zero-length arc connects each final state with the required residue to a
common sink. Every bounded feasible assignment gives a source-to-sink path of
the same cost, and every such path decodes to a bounded feasible assignment
whose objective equals the path length.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

namespace RationalCongruence

noncomputable section

variable {m n : ℕ}

/-- Vertices of the staged residue graph, comprising stage-indexed residue states and the
distinguished sink `none`. -/
abbrev Vertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :=
  Option (Σ t : Fin (n + 1), states a b t)

/-- The nonterminal arcs choose the next variable value modulo the common data modulus; the
terminal arcs connect a final-stage state matching `b mod 1` to the sink. -/
abbrev Arc
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :=
  (Σ j : Fin n, states a b j.castSucc ×
      Fin (modulus a b)) ⊕
    terminalStates a b

/-- The source vertex at the zero residue of stage zero. -/
def sourceVertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Vertex a b :=
  some ⟨0, ⟨(fun _ : Fin m ↦ (0 : ℚ)), zero_mem_states a b⟩⟩

/-- The distinguished sink of the staged residue graph. -/
def sinkVertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Vertex a b :=
  none

/-- The successor-stage state reached by a nonterminal arc in the residue graph. -/
def stepTarget
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (e : Σ j : Fin n, states a b j.castSucc ×
        Fin (modulus a b)) :
    Σ t : Fin (n + 1), states a b t :=
  ⟨e.1.succ, ⟨stepResidue a e.1 e.2.1 e.2.2,
    stepResidue_mem_states a b e.1 e.2.1 e.2.2⟩⟩

/-- The tail of an arc, given by its preceding stage state or its terminal stage state. -/
def arcTail
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    Arc a b → Vertex a b
  | Sum.inl e => some ⟨e.1.castSucc, e.2.1⟩
  | Sum.inr e => some ⟨Fin.last n, e.1⟩

/-- The head of an arc, given by the successor stage state for a variable choice and by the
sink for a terminal arc. -/
def arcHead
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    Arc a b → Vertex a b
  | Sum.inl e => some (stepTarget a b e)
  | Sum.inr _ => sinkVertex a b

/-- Arc lengths are given by the objective coefficient times the chosen representative on a
nonterminal arc and by zero on a terminal arc. -/
def arcLength
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ) :
    Arc a b → ℝ
  | Sum.inl e => (c e.1 : ℝ) * ((e.2.2 : ℕ) : ℝ)
  | Sum.inr _ => 0

/-- The shortest-path problem on the staged residue graph, with the stage-zero zero-residue source,
the terminal sink and arc lengths induced by the objective coefficients. -/
def shortestPathProblem
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ) :
    ShortestPathLinearProgram (Vertex a b) (Arc a b) where
  tail := arcTail a b
  head := arcHead a b
  s := sourceVertex a b
  t := sinkVertex a b
  length := arcLength a b c

/-- The shortest-path problem starts at the stage-zero zero-residue vertex. -/
@[simp] theorem shortestPathProblem_s
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ) :
    (shortestPathProblem a b c).s = sourceVertex a b := rfl

/-- The target of the shortest-path problem is the distinguished sink. -/
@[simp] theorem shortestPathProblem_t
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ) :
    (shortestPathProblem a b c).t = sinkVertex a b := rfl

/-- The tail of an arc in the shortest-path problem is given by `arcTail`. -/
@[simp] theorem shortestPathProblem_tail
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (e : Arc a b) :
    (shortestPathProblem a b c).tail e = arcTail a b e := rfl

/-- The head of an arc in the shortest-path problem is given by `arcHead`. -/
@[simp] theorem shortestPathProblem_head
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (e : Arc a b) :
    (shortestPathProblem a b c).head e = arcHead a b e := rfl

/-- The length of an arc in the shortest-path problem is given by `arcLength`. -/
@[simp] theorem shortestPathProblem_length
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (e : Arc a b) :
    (shortestPathProblem a b c).length e = arcLength a b c e := rfl

/-- The suffix objective beginning at stage `t` is the contribution of
all variables whose stage has not yet been traversed. -/
def suffixObjective
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (t : Fin (n + 1))
    (x : BoundedAssignment a b) : ℝ :=
  Finset.sum (Finset.univ.filter fun j : Fin n ↦ t.1 ≤ j.1) fun j ↦
    (c j : ℝ) * ((x j : ℕ) : ℝ)

/-- Once the walk reaches the final stage, no objective contribution
remains. -/
theorem suffixObjective_last
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b) :
    suffixObjective (a := a) (b := b) c (Fin.last n) x = 0 := by
  -- No index in `Fin n` lies at or beyond the final stage.
  have hfilter :
      Finset.univ.filter (fun j : Fin n ↦ (Fin.last n : Fin (n + 1)).1 ≤ j.1) = ∅ := by
    ext j
    simp [not_le_of_gt j.2]
  rw [suffixObjective, hfilter]
  simp

/-- The suffix objective at stage `j.castSucc` splits into the stage-`j`
arc cost plus the remaining suffix objective. -/
theorem suffixObjective_castSucc
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n) :
    suffixObjective (a := a) (b := b) c j.castSucc x =
      (c j : ℝ) * ((x j : ℕ) : ℝ) +
        suffixObjective (a := a) (b := b) c j.succ x := by
  have hfilter :
      Finset.univ.filter (fun k : Fin n ↦ j.castSucc.1 ≤ k.1) =
        insert j (Finset.univ.filter fun k : Fin n ↦ j.succ.1 ≤ k.1) := by
    ext k
    by_cases hk : k = j
    · subst hk
      simp
    · simp [hk]
      omega
  -- Split the current-stage term from the strictly later suffix.
  rw [suffixObjective, hfilter, Finset.sum_insert]
  · simp [suffixObjective]
  · simp

/-- The stage-`0` suffix objective is the full bounded objective. -/
theorem suffixObjective_zero
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b) :
    suffixObjective (a := a) (b := b) c 0 x =
      boundedObjective a b c x := by
  -- Every variable index belongs to the stage-`0` suffix.
  simp [suffixObjective, boundedObjective, objective]

/-- The canonical vertex at stage `t` records the residue produced by a
bounded assignment after traversing the first `t` stages. -/
def stageVertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1))
    (x : BoundedAssignment a b) : Vertex a b :=
  some ⟨t,
    ⟨partialResidue a t (fun j ↦ (x j : ℕ)),
      partialResidue_mem_states_of_bounded a b t x⟩⟩

/-- Equal stage residues determine the same canonical stage vertex. -/
theorem stageVertex_eq_of_residue_eq
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1))
    (x y : BoundedAssignment a b)
    (hres :
      partialResidue a t (fun j ↦ (x j : ℕ)) =
        partialResidue a t (fun j ↦ (y j : ℕ))) :
    stageVertex a b t x = stageVertex a b t y := by
  -- Reduce the packaged vertex equality to equality of the underlying residue functions.
  simpa [stageVertex, hres]

/-- Bounded assignments with the same prefix define the same canonical
stage vertex. -/
theorem stageVertex_eq_of_eqOn_prefix
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1))
    (x y : BoundedAssignment a b)
    (hxy : ∀ j : Fin n, j.1 < t.1 → x j = y j) :
    stageVertex a b t x =
      stageVertex a b t y := by
  -- Convert prefix agreement of bounded values into equality of the visible partial residues.
  apply stageVertex_eq_of_residue_eq
  exact partialResidue_eq_of_eqOn_prefix a t
    (fun j ↦ (x j : ℕ)) (fun j ↦ (y j : ℕ))
    (fun j hj ↦ by simpa using congrArg Fin.val (hxy j hj))

/-- Every bounded assignment realizes the distinguished source vertex at
stage `0`. -/
theorem sourceVertex_eq_stageVertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b) :
    sourceVertex a b = stageVertex a b 0 x := by
  have hzero := partialResidue_zero (a := a) (b := b) x
  -- The stage-`0` canonical residue is exactly the zero residue used to define the source.
  simpa [sourceVertex, stageVertex, hzero]

/-- After updating stage `j` to the bounded value `u`, the canonical
stage-`j + 1` vertex is exactly the head reached by that choice. -/
theorem stageVertex_succ_update
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n)
    (u : Fin (modulus a b)) :
    stageVertex a b j.succ (Function.update x j u) =
      some
        ⟨j.succ,
          ⟨stepResidue a j
              (partialResidue a j.castSucc (fun k ↦ (x k : ℕ))) u,
            stepResidue_mem_states a b j
              ⟨partialResidue a j.castSucc (fun k ↦ (x k : ℕ)),
                partialResidue_mem_states_of_bounded a b j.castSucc x⟩
              u⟩⟩ := by
  -- Compare the underlying residues, then use proof irrelevance for the
  -- packaged sigma/subtype vertex.
  have hres :
      partialResidue a j.succ
        (fun k ↦ ((Function.update x j u) k : ℕ)) =
        stepResidue a j
          (partialResidue a j.castSucc (fun k ↦ (x k : ℕ))) u :=
    partialResidue_succ_update a b x j u
  simpa [stageVertex, hres]

/-- The canonical nonterminal arc at stage `j` uses the residue already
generated by the bounded assignment and labels the arc by the chosen bounded value `x j`. -/
def stepArc
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n) : Arc a b :=
  Sum.inl
    ⟨j,
      ⟨⟨partialResidue a j.castSucc (fun k ↦ (x k : ℕ)),
          partialResidue_mem_states_of_bounded a b j.castSucc x⟩,
        x j⟩⟩

/-- The canonical nonterminal arc starts at the corresponding canonical
stage vertex. -/
theorem stepArc_tail
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n) :
    arcTail a b (stepArc a b x j) =
      stageVertex a b j.castSucc x := by
  -- The step arc is constructed from the stage-`j` residue state of `x`.
  rfl

/-- The canonical nonterminal arc lands at the next canonical stage
vertex of the same bounded assignment. -/
theorem stepArc_head
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n) :
    arcHead a b (stepArc a b x j) =
      stageVertex a b j.succ x := by
  -- The stage-`j + 1` residue of `x` is obtained by taking the step labeled by `x j`.
  simpa [stepArc, arcHead, stepTarget,
    stageVertex_succ_update] using
    (stageVertex_succ_update a b x j (x j)).symm

/-- The canonical nonterminal arc contributes exactly the stage-`j`
objective term. -/
theorem stepArc_length
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n) :
    arcLength a b c (stepArc a b x j) =
      (c j : ℝ) * ((x j : ℕ) : ℝ) := by
  -- The arc length was defined precisely from the chosen stage label.
  rfl

/-- The canonical terminal arc is the unique final-stage arc witnessing
feasibility of a bounded assignment. -/
def terminalArc
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) : Arc a b :=
  Sum.inr
    ⟨⟨partialResidue a (Fin.last n) (fun j ↦ (x j : ℕ)),
        partialResidue_mem_states_of_bounded a b (Fin.last n) x⟩,
      terminalState_mem a b x hx⟩

/-- The canonical terminal arc starts at the canonical final-stage
vertex. -/
theorem terminalArc_tail
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) :
    arcTail a b (terminalArc a b x hx) =
      stageVertex a b (Fin.last n) x := by
  -- The terminal arc is built from the canonical final-stage state of `x`.
  rfl

/-- The canonical terminal arc ends at the distinguished sink. -/
theorem terminalArc_head
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) :
    arcHead a b (terminalArc a b x hx) =
      sinkVertex a b := by
  -- Terminal arcs are defined to point directly to the sink.
  rfl

/-- The canonical terminal arc has zero length. -/
theorem terminalArc_length
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) :
    arcLength a b c (terminalArc a b x hx) = 0 := by
  -- The terminal arc carries no objective cost.
  rfl

/-- No arc leaves the sink vertex, so every walk from the sink to itself
is empty. -/
theorem walk_from_sink_nil
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (p : List (Arc a b))
    (hwalk :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (sinkVertex a b) (sinkVertex a b) p) :
    p = [] := by
  cases p with
  | nil =>
      rfl
  | cons e p =>
      rcases hwalk with ⟨htail, _⟩
      -- No arc has tail equal to the sink vertex `none`.
      cases e <;> cases htail

/-- A final-stage canonical vertex that belongs to the terminal-state
filter already satisfies the congruence system. -/
theorem feasible_of_terminal_stageVertex
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (r : states a b (Fin.last n))
    (hvertex : stageVertex a b (Fin.last n) x = some ⟨Fin.last n, r⟩)
    (hr : r ∈ terminalStates a b) :
    IsBoundedFeasible a b x := by
  have hrhs : (r : Fin m → ℚ) = rhsResidue b :=
    (mem_terminalStates_iff a b r).1 hr
  have hstage :
      partialResidue a (Fin.last n) (fun j ↦ (x j : ℕ)) = (r : Fin m → ℚ) := by
    -- Strip the sigma/subtype packaging from the canonical final-stage vertex equality.
    have hstate :
        (⟨partialResidue a (Fin.last n) (fun j ↦ (x j : ℕ)),
          partialResidue_mem_states_of_bounded a b (Fin.last n) x⟩ :
            states a b (Fin.last n)) = r := by
      simpa [stageVertex] using hvertex
    exact congrArg (fun z : states a b (Fin.last n) => (z : Fin m → ℚ))
      hstate
  -- Terminal-state membership rewrites the final-stage residue to `b mod 1`.
  unfold IsBoundedFeasible IsFeasible
  exact hstage.trans hrhs

/-- Every vertex visited by a directed walk from stage `t` is either the
sink or a stage vertex with index at least `t`. -/
theorem walkVerticesFrom_stage_lower_bound
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (t : Fin (n + 1))
    (r : states a b t)
    (p : List (Arc a b))
    (hwalk :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (some ⟨t, r⟩) (sinkVertex a b) p) :
    ∀ w ∈ (shortestPathProblem a b c).walkVerticesFrom (some ⟨t, r⟩) p,
      w = sinkVertex a b ∨
        ∃ s, ∃ r' : states a b s, w = some ⟨s, r'⟩ ∧ t.1 ≤ s.1 := by
  induction p generalizing t r with
  | nil =>
      intro w hw
      -- The empty walk visits only its starting stage vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom] at hw
      subst hw
      exact Or.inr ⟨t, r, rfl, le_rfl⟩
  | cons e p ih =>
      rcases hwalk with ⟨htail, hrest⟩
      intro w hw
      rw [ShortestPathLinearProgram.walkVerticesFrom] at hw
      rcases List.mem_cons.1 hw with rfl | hwTail
      · exact Or.inr ⟨t, r, rfl, le_rfl⟩
      · cases e with
        | inl e =>
            cases htail
            let rnext : states a b e.1.succ :=
              ⟨stepResidue a e.1 e.2.1 e.2.2,
                stepResidue_mem_states a b e.1 e.2.1 e.2.2⟩
            have hrest' :
                (shortestPathProblem a b c).IsDirectedWalkFromTo
                  (some ⟨e.1.succ, rnext⟩) (sinkVertex a b) p := by
              simpa [shortestPathProblem, arcHead,
                stepTarget, rnext] using hrest
            -- Every later visited nonterminal vertex lies in a stage strictly after `e.1.castSucc`.
            rcases ih (t := e.1.succ) (r := rnext) hrest' w hwTail with hsink | hstage
            · exact Or.inl hsink
            · rcases hstage with ⟨s, r', hwEq, hsle⟩
              have hsucc_le : e.1.castSucc.1 + 1 ≤ s.1 := by
                simpa using hsle
              exact Or.inr ⟨s, r', hwEq, by omega⟩
        | inr e =>
            cases htail
            have hpnil := walk_from_sink_nil a b c p hrest
            subst hpnil
            -- After a terminal arc, the only remaining visited vertex is the sink itself.
            left
            simpa [ShortestPathLinearProgram.walkVerticesFrom, arcHead, sinkVertex] using hwTail

/-- Every directed walk from a stage vertex to the sink is automatically
vertex-simple because stages strictly increase until the sink is reached. -/
theorem walkVerticesFrom_stage_nodup
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (t : Fin (n + 1))
    (r : states a b t)
    (p : List (Arc a b))
    (hwalk :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (some ⟨t, r⟩) (sinkVertex a b) p) :
    ((shortestPathProblem a b c).walkVerticesFrom (some ⟨t, r⟩) p).Nodup := by
  induction p generalizing t r with
  | nil =>
      -- The empty walk visits exactly one vertex.
      simp [ShortestPathLinearProgram.walkVerticesFrom]
  | cons e p ih =>
      rcases hwalk with ⟨htail, hrest⟩
      rw [ShortestPathLinearProgram.walkVerticesFrom]
      refine List.nodup_cons.mpr ?_
      constructor
      · intro hmem
        cases e with
        | inl e =>
            cases htail
            let rnext : states a b e.1.succ :=
              ⟨stepResidue a e.1 e.2.1 e.2.2,
                stepResidue_mem_states a b e.1 e.2.1 e.2.2⟩
            have hrest' :
                (shortestPathProblem a b c).IsDirectedWalkFromTo
                  (some ⟨e.1.succ, rnext⟩) (sinkVertex a b) p := by
              simpa [shortestPathProblem, arcHead,
                stepTarget, rnext] using hrest
            have hbound :=
              walkVerticesFrom_stage_lower_bound a b c e.1.succ rnext p hrest'
                (some ⟨e.1.castSucc, e.2.1⟩) hmem
            rcases hbound with hsink | ⟨s, r', hwEq, hsle⟩
            · cases hsink
            · cases hwEq
              have hnot : ¬ e.1.succ.1 ≤ e.1.castSucc.1 := by
                simpa using Nat.not_succ_le_self e.1.1
              exact hnot hsle
        | inr e =>
            cases htail
            have hpnil := walk_from_sink_nil a b c p hrest
            subst hpnil
            have hsink :
                some ⟨Fin.last n, e.1⟩ = arcHead a b (Sum.inr e) := by
              simpa [ShortestPathLinearProgram.walkVerticesFrom] using hmem
            simp [arcHead, sinkVertex] at hsink
      · cases e with
        | inl e =>
            cases htail
            let rnext : states a b e.1.succ :=
              ⟨stepResidue a e.1 e.2.1 e.2.2,
                stepResidue_mem_states a b e.1 e.2.1 e.2.2⟩
            have hrest' :
                (shortestPathProblem a b c).IsDirectedWalkFromTo
                  (some ⟨e.1.succ, rnext⟩) (sinkVertex a b) p := by
              simpa [shortestPathProblem, arcHead,
                stepTarget, rnext] using hrest
            exact ih (t := e.1.succ) (r := rnext) hrest'
        | inr e =>
            cases htail
            have hpnil := walk_from_sink_nil a b c p hrest
            subst hpnil
            simp [ShortestPathLinearProgram.walkVerticesFrom]

/-- Starting from any canonical stage vertex of a feasible bounded
assignment, there is a directed suffix walk to the sink whose length is the remaining suffix
objective. -/
theorem exists_walk_from_stage
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x)
    (t : Fin (n + 1)) :
    ∃ p : List (Arc a b),
      (shortestPathProblem a b c).IsDirectedWalkFromTo
          (stageVertex a b t x) (sinkVertex a b) p ∧
        (shortestPathProblem a b c).pathLength p =
          suffixObjective (a := a) (b := b) c t x := by
  induction t using Fin.reverseInduction with
  | last =>
      refine ⟨[terminalArc a b x hx], ?_, ?_⟩
      · -- At the final stage, the canonical terminal arc reaches the sink in one step.
        refine ⟨terminalArc_tail a b x hx, ?_⟩
        simpa [ShortestPathLinearProgram.IsDirectedWalkFromTo,
          terminalArc_head]
      · -- The terminal arc has zero length, matching the empty suffix objective.
        simp [ShortestPathLinearProgram.pathLength, terminalArc_length,
          suffixObjective_last]
  | cast j ih =>
      rcases ih with ⟨p, hwalk, hlen⟩
      refine ⟨stepArc a b x j :: p, ?_, ?_⟩
      · -- Prefix the recursive suffix walk by the canonical stage-`j` step arc.
        refine ⟨stepArc_tail a b x j, ?_⟩
        simpa [stepArc_head a b x j] using hwalk
      · -- The prefixed path length is the current arc cost plus the remaining suffix objective.
        calc
          (shortestPathProblem a b c).pathLength (stepArc a b x j :: p) =
              arcLength a b c (stepArc a b x j) +
                (shortestPathProblem a b c).pathLength p := by
            simp [ShortestPathLinearProgram.pathLength]
          _ =
              (c j : ℝ) * ((x j : ℕ) : ℝ) +
                suffixObjective (a := a) (b := b) c j.succ x := by
            rw [stepArc_length, hlen]
          _ = suffixObjective (a := a) (b := b) c j.castSucc x := by
            simpa [suffixObjective_castSucc]

/-- Any directed walk from a canonical stage vertex to the sink decodes
to a bounded feasible assignment whose remaining suffix objective equals the walk length. -/
theorem exists_assignment_of_walk_from_stage
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (t : Fin (n + 1))
    (r : states a b t)
    (p : List (Arc a b))
    (x₀ : BoundedAssignment a b)
    (hvertex : stageVertex a b t x₀ = some ⟨t, r⟩)
    (hwalk :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (some ⟨t, r⟩) (sinkVertex a b) p) :
    ∃ x : BoundedAssignment a b,
      (∀ k : Fin n, k.1 < t.1 → x k = x₀ k) ∧
        IsBoundedFeasible a b x ∧
          stageVertex a b t x = some ⟨t, r⟩ ∧
            (shortestPathProblem a b c).pathLength p =
              suffixObjective (a := a) (b := b) c t x := by
  induction p generalizing t r x₀ with
  | nil =>
      -- A canonical stage vertex is never the sink, so the empty walk case is impossible.
      simp [ShortestPathLinearProgram.IsDirectedWalkFromTo, sinkVertex] at hwalk
  | cons e p ih =>
      rcases hwalk with ⟨htail, hrest⟩
      cases e with
      | inl e =>
          cases htail
          let x₁ : BoundedAssignment a b := Function.update x₀ e.1 e.2.2
          let r₁ : states a b e.1.succ :=
            ⟨stepResidue a e.1 e.2.1 e.2.2,
              stepResidue_mem_states a b e.1 e.2.1 e.2.2⟩
          have hprefixResidue :
              partialResidue a e.1.castSucc (fun k ↦ (x₀ k : ℕ)) =
                (e.2.1 : Fin m → ℚ) := by
            -- The carried witness `x₀` realizes the stage state attached to the first arc.
            have hstate :
                (⟨partialResidue a e.1.castSucc (fun k ↦ (x₀ k : ℕ)),
                  partialResidue_mem_states_of_bounded a b e.1.castSucc x₀⟩ :
                    states a b e.1.castSucc) = e.2.1 := by
              simpa [stageVertex] using hvertex
            exact congrArg
              (fun z : states a b e.1.castSucc => (z : Fin m → ℚ)) hstate
          have hvertex₁ :
              stageVertex a b e.1.succ x₁ = some ⟨e.1.succ, r₁⟩ := by
            -- Rewrite the head state through the carried witness before recursing.
            simpa [x₁, r₁, stepTarget, hprefixResidue] using
              stageVertex_succ_update a b x₀ e.1 e.2.2
          have hrest' :
              (shortestPathProblem a b c).IsDirectedWalkFromTo
                (some ⟨e.1.succ, r₁⟩) (sinkVertex a b) p := by
            simpa [arcHead, stepTarget, r₁] using hrest
          rcases ih (t := e.1.succ) (r := r₁) (x₀ := x₁) hvertex₁ hrest' with
            ⟨x, hprefix, hfeas, hstage, hlen⟩
          refine ⟨x, ?_, hfeas, ?_, ?_⟩
          · -- Earlier coordinates stay fixed because the first update only touches index `e.1`.
            intro k hk
            have hk' : k.1 < e.1.succ.1 := by
              exact lt_trans hk (Nat.lt_succ_self _)
            have hk_ne : k ≠ e.1 := ne_of_lt hk
            calc
              x k = x₁ k := hprefix k hk'
              _ = x₀ k := by
                simp [x₁, hk_ne]
          · -- Prefix agreement transfers the canonical stage-`e.1.castSucc` vertex back to `x`.
            calc
              stageVertex a b e.1.castSucc x =
                  stageVertex a b e.1.castSucc x₀ := by
                exact stageVertex_eq_of_eqOn_prefix a b e.1.castSucc x x₀
                  (fun k hk ↦ by
                    have hk' : k.1 < e.1.succ.1 := by
                      exact lt_trans hk (Nat.lt_succ_self _)
                    have hk_ne : k ≠ e.1 := ne_of_lt hk
                    calc
                      x k = x₁ k := hprefix k hk'
                      _ = x₀ k := by
                        simp [x₁, hk_ne])
              _ = some ⟨e.1.castSucc, e.2.1⟩ := hvertex
          · -- The first arc contributes coordinate `e.1`, and the recursive tail is the suffix.
            have hxj : x e.1 = e.2.2 := by
              have hjlt : e.1.1 < e.1.succ.1 := by simpa
              calc
                x e.1 = x₁ e.1 := hprefix e.1 hjlt
                _ = e.2.2 := by simp [x₁]
            calc
              (shortestPathProblem a b c).pathLength (Sum.inl e :: p) =
                  arcLength a b c (Sum.inl e) +
                    (shortestPathProblem a b c).pathLength p := by
                simp [ShortestPathLinearProgram.pathLength]
              _ =
                  (c e.1 : ℝ) * ((e.2.2 : ℕ) : ℝ) +
                    suffixObjective (a := a) (b := b) c e.1.succ x := by
                rw [hlen]
                rfl
              _ =
                  (c e.1 : ℝ) * ((x e.1 : ℕ) : ℝ) +
                    suffixObjective (a := a) (b := b) c e.1.succ x := by
                rw [hxj]
              _ = suffixObjective (a := a) (b := b) c e.1.castSucc x := by
                symm
                simpa [suffixObjective_castSucc]
      | inr e =>
          cases htail
          have hpnil := walk_from_sink_nil a b c p hrest
          subst hpnil
          refine ⟨x₀, ?_, ?_, hvertex, ?_⟩
          · -- No earlier coordinate changes occur in the terminal branch.
            intro k hk
            rfl
          · -- Terminal-state membership closes feasibility at the final stage.
            exact feasible_of_terminal_stageVertex a b x₀ e.1 hvertex e.2
          · -- A terminal arc has zero length, matching the final-stage suffix objective.
            simp [ShortestPathLinearProgram.pathLength, arcLength,
              suffixObjective_last]

/-- Every bounded feasible assignment yields a source-to-sink path in the staged residue graph
with length equal to its objective value. -/
theorem exists_stPath_of_boundedFeasible
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) :
    ∃ p : List (Arc a b),
      (shortestPathProblem a b c).IsStPath p ∧
        (shortestPathProblem a b c).pathLength p =
          boundedObjective a b c x :=
  by
  let r0 : states a b 0 :=
    ⟨(fun _ : Fin m ↦ (0 : ℚ)), zero_mem_states a b⟩
  rcases exists_walk_from_stage a b c x hx 0 with ⟨p, hwalk, hlen⟩
  have hsource0 : stageVertex a b 0 x = some ⟨0, r0⟩ := by
    simpa [r0, sourceVertex] using
      (sourceVertex_eq_stageVertex a b x).symm
  have hwalk0 :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (some ⟨0, r0⟩) (sinkVertex a b) p := by
    simpa [hsource0] using hwalk
  have hnodup :
      ((shortestPathProblem a b c).walkVerticesFrom (some ⟨0, r0⟩) p).Nodup :=
    walkVerticesFrom_stage_nodup a b c 0 r0 p hwalk0
  refine ⟨p, ?_, ?_⟩
  · -- The staged walk from the source is an `s,t`-path because the visited vertices are nodup.
    change (shortestPathProblem a b c).IsStWalk p ∧
      ((shortestPathProblem a b c).walkVerticesFrom
        ((shortestPathProblem a b c).s) p).Nodup
    constructor
    · simpa [ShortestPathLinearProgram.IsStWalk, shortestPathProblem_s,
        shortestPathProblem_t, sourceVertex, r0] using hwalk0
    · simpa [shortestPathProblem_s, sourceVertex, r0] using hnodup
  · -- The source-stage suffix objective is the full bounded objective.
    simpa [suffixObjective_zero] using hlen

/-- Every source-to-sink path in the staged residue graph yields a bounded feasible assignment
with objective value equal to the path length. -/
theorem exists_boundedFeasible_of_stPath
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (p : List (Arc a b))
    (hp : (shortestPathProblem a b c).IsStPath p) :
    ∃ x : BoundedAssignment a b,
      IsBoundedFeasible a b x ∧
        boundedObjective a b c x =
          (shortestPathProblem a b c).pathLength p :=
  by
  let x₀ : BoundedAssignment a b := fun _ ↦ ⟨0, modulus_pos a b⟩
  let r₀ : states a b 0 :=
    ⟨(fun _ : Fin m ↦ (0 : ℚ)), zero_mem_states a b⟩
  have hvertex₀ : stageVertex a b 0 x₀ = some ⟨0, r₀⟩ := by
    -- The all-zero bounded assignment realizes the canonical source vertex.
    simpa [x₀, r₀, sourceVertex] using
      (sourceVertex_eq_stageVertex a b x₀).symm
  have hwalk :
      (shortestPathProblem a b c).IsDirectedWalkFromTo
        (some ⟨0, r₀⟩) (sinkVertex a b) p := by
    -- Read the `s,t`-path witness as a directed walk from the explicit source stage vertex.
    simpa [ShortestPathLinearProgram.IsStPath, ShortestPathLinearProgram.IsStWalk,
      shortestPathProblem_s, shortestPathProblem_t,
      sourceVertex, r₀] using hp.1
  rcases exists_assignment_of_walk_from_stage a b c 0 r₀ p x₀ hvertex₀ hwalk with
    ⟨x, -, hfeas, -, hlen⟩
  refine ⟨x, hfeas, ?_⟩
  -- Stage `0` sees the full objective, so the decoded walk length is the bounded objective value.
  simpa [suffixObjective_zero] using hlen.symm

end

end RationalCongruence
