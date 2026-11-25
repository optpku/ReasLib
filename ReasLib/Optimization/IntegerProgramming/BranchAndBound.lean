module

public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.IntegerProgramming.Branching
public import Mathlib.Order.WithBot
import Mathlib.Tactic

public section

namespace MilpBranchAndBound

/-- A state of a generic MILP branch-and-bound run records the current active-node list, current
lower bound, and optional incumbent feasible point. -/
structure State (n m : ℕ) where
  activeNodes : List (Set (MixedRealPoint n m))
  lowerBound : WithBot ℝ
  incumbent : Option (MixedRealPoint n m)

/-- The number of active branch-and-bound nodes recorded in an execution state. -/
def State.activeNodeCount {n m : ℕ} (s : State n m) : ℕ := s.activeNodes.length

/-- The initial branch-and-bound state starts from the root relaxation `P₀`, the initial lower
bound `L₀`, and the optional initial incumbent. -/
@[expose] def initial {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) : State n m where
  activeNodes := [P₀]
  lowerBound := L₀
  incumbent := incumbent₀

/-- The root active-node list in `initial P₀ L₀ incumbent₀` is exactly `[P₀]`. -/
@[simp] theorem initial_activeNodes {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).activeNodes = [P₀] := rfl

/-- The initial lower bound in `initial P₀ L₀ incumbent₀` is `L₀`. -/
@[simp] theorem initial_lowerBound {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).lowerBound = L₀ := rfl

/-- The initial incumbent in `initial P₀ L₀ incumbent₀` is `incumbent₀`. -/
@[simp] theorem initial_incumbent {n m : ℕ} (P₀ : Set (MixedRealPoint n m)) (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m)) :
    (initial P₀ L₀ incumbent₀).incumbent = incumbent₀ := rfl

/-- `incumbentSpec S c h L incumbent` means that `incumbent`, when present, is a feasible point of
`S` whose objective value equals the stored lower bound `L`, and that `none` is allowed only at
the value `⊥`. -/
def incumbentSpec {n m : ℕ} (S : Set (MixedRealPoint n m)) (c : Fin n → ℝ) (h : Fin m → ℝ)
    (L : WithBot ℝ) (incumbent : Option (MixedRealPoint n m)) : Prop :=
  (incumbent = none → L = ⊥) ∧
    ∀ xy, incumbent = some xy →
      xy ∈ S ∧ (mixed_linear_objective c h xy : WithBot ℝ) = L

/-- `incumbentSpec S c h L none` says exactly that the stored lower bound is `⊥`. -/
@[simp] theorem incumbentSpec_none_iff {n m : ℕ} {S : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ} {h : Fin m → ℝ} {L : WithBot ℝ} :
    incumbentSpec S c h L none ↔ L = ⊥ := by
  simp [incumbentSpec]

/-- `incumbentSpec S c h L (some xy)` says exactly that `xy` is feasible for `S` and realizes the
stored lower bound `L`. -/
@[simp] theorem incumbentSpec_some_iff {n m : ℕ} {S : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ} {h : Fin m → ℝ} {L : WithBot ℝ} {xy : MixedRealPoint n m} :
    incumbentSpec S c h L (some xy) ↔
      xy ∈ S ∧ (mixed_linear_objective c h xy : WithBot ℝ) = L := by
  simp [incumbentSpec]


/-- A percentage-based branch-and-bound stopping condition requiring the incumbent objective
value `zBar` to reach the factor `(1 - p / 100)` of the current global upper bound. -/
def relativeGapStep (p zBar upperBound : ℝ) : Prop :=
  (1 - p / 100) * upperBound ≤ zBar

/-- If a nonnegative percentage `p` is at most `100`, a positive optimum `zStar` is bounded by
the current upper bound, and `relativeGapStep` holds, then the incumbent ratio is at least
`1 - p / 100`. -/
theorem relativeGapStep_spec
    {p zBar zStar upperBound : ℝ}
    (hp_nonneg : 0 ≤ p)
    (hp_le_hundred : p ≤ 100)
    (hzStar_pos : 0 < zStar)
    (hupper : zStar ≤ upperBound)
    (hstep : relativeGapStep p zBar upperBound) :
    zBar / zStar ≥ 1 - p / 100 := by
  have hstep_expanded : (1 - p / 100) * upperBound ≤ zBar := by
    simpa only [relativeGapStep] using hstep
  have hp_range : p ∈ Set.Icc (0 : ℝ) 100 := ⟨hp_nonneg, hp_le_hundred⟩
  have hfactor_nonneg : 0 ≤ 1 - p / 100 := by
    linarith [hp_range.2]
  have hscaled : (1 - p / 100) * zStar ≤ (1 - p / 100) * upperBound :=
    mul_le_mul_of_nonneg_left hupper hfactor_nonneg
  have hproduct : (1 - p / 100) * zStar ≤ zBar :=
    hscaled.trans hstep_expanded
  exact (le_div_iff₀ hzStar_pos).2 hproduct

/-- Pruning by infeasibility removes an active node whose relaxation polyhedron is empty and leaves
the lower bound and incumbent unchanged. -/
def pruneByInfeasibility
    {n m : ℕ}
    (σ τ : State n m) : Prop :=
  ∃ pre P suffix,
    σ.activeNodes = pre ++ P :: suffix ∧
      P = ∅ ∧
      τ.activeNodes = pre ++ suffix ∧
      τ.lowerBound = σ.lowerBound ∧
      τ.incumbent = σ.incumbent

/-- Pruning by integrality removes an active node whose LP optimum is attained at a feasible mixed
integer point, updates the lower bound to `max {L, z}`, and records the optimum as the incumbent
when it strictly improves the bound. -/
def pruneByIntegrality
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (σ τ : State n m) : Prop :=
  ∃ pre P suffix xy z,
    σ.activeNodes = pre ++ P :: suffix ∧
      xy ∈ P ∧
      IsGreatest (mixed_linear_objective c h '' P) z ∧
      mixed_linear_objective c h xy = z ∧
      xy ∈ mixed_integer_lattice n m ∧
      xy ∈ S ∧
      τ.activeNodes = pre ++ suffix ∧
      τ.lowerBound = max σ.lowerBound (z : WithBot ℝ) ∧
      (σ.lowerBound < (z : WithBot ℝ) ∧ τ.incumbent = some xy ∨
        (z : WithBot ℝ) ≤ σ.lowerBound ∧ τ.incumbent = σ.incumbent)

/-- Pruning by bound removes an active node when the selected LP maximizer fails membership in
the intersection of the mixed-integer lattice and the feasible set `S`, and its objective value
`z` is at most the current lower bound. The lower bound and incumbent are preserved. -/
def pruneByBound
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (σ τ : State n m) : Prop :=
  ∃ pre P suffix xy z,
    σ.activeNodes = pre ++ P :: suffix ∧
      xy ∈ P ∧
      IsGreatest (mixed_linear_objective c h '' P) z ∧
      mixed_linear_objective c h xy = z ∧
      ¬ (xy ∈ mixed_integer_lattice n m ∧ xy ∈ S) ∧
      (z : WithBot ℝ) ≤ σ.lowerBound ∧
      τ.activeNodes = pre ++ suffix ∧
      τ.lowerBound = σ.lowerBound ∧
      τ.incumbent = σ.incumbent

/-- Branching replaces an active node with its floor and ceiling split children at a fractional
integer-variable coordinate of the selected LP maximizer. That maximizer has objective value
strictly above the current lower bound and fails membership in the intersection of the
mixed-integer lattice and the feasible set `S`. The resulting active nodes may be permuted,
and the lower bound and incumbent are preserved. -/
def branchOnFractional
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (σ τ : State n m) : Prop :=
  ∃ pre P suffix xy z j,
    σ.activeNodes = pre ++ P :: suffix ∧
      xy ∈ P ∧
      IsGreatest (mixed_linear_objective c h '' P) z ∧
      mixed_linear_objective c h xy = z ∧
      ¬ (xy ∈ mixed_integer_lattice n m ∧ xy ∈ S) ∧
      σ.lowerBound < (z : WithBot ℝ) ∧
      Int.fract (xy.1 j) ≠ 0 ∧
      List.Perm τ.activeNodes
        (leftChild P j (xy.1 j) :: rightChild P j (xy.1 j) :: (pre ++ suffix)) ∧
      τ.lowerBound = σ.lowerBound ∧
      τ.incumbent = σ.incumbent

/-- One step of MILP branch-and-bound is an infeasibility, integrality, or bound pruning step,
or a branching step on a fractional integer-variable coordinate. -/
def stagewiseClause
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (σ τ : State n m) : Prop :=
  pruneByInfeasibility σ τ ∨
    pruneByIntegrality S c h σ τ ∨
    pruneByBound S c h σ τ ∨
    branchOnFractional S c h σ τ

/-- The one-step MILP branch-and-bound relation holds exactly when one of the three pruning
relations or fractional branching holds. -/
theorem stagewiseClause_iff
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (σ τ : State n m) :
    stagewiseClause S c h σ τ ↔
      pruneByInfeasibility σ τ ∨
        pruneByIntegrality S c h σ τ ∨
        pruneByBound S c h σ τ ∨
        branchOnFractional S c h σ τ :=
  Iff.rfl

/-- `IsAlgorithm S P₀ c h L₀ incumbent₀ run` certifies a MILP branch-and-bound run.
The feasible set `S` lies in the mixed-integer lattice and in the root relaxation `P₀`.
The run starts with `P₀` as its sole active node and with the prescribed lower bound `L₀`
and optional incumbent `incumbent₀`. The incumbent specification holds at every stage,
and each state with active nodes advances by one of the four stagewise cases. -/
structure IsAlgorithm
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (P₀ : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m))
    (run : ℕ → State n m) : Prop where
  subsetLattice : S ⊆ mixed_integer_lattice n m
  subsetRoot : S ⊆ P₀
  initialRun : run 0 = initial P₀ L₀ incumbent₀
  incumbentInvariant : ∀ k, incumbentSpec S c h (run k).lowerBound (run k).incumbent
  stagewiseStep : ∀ k, (run k).activeNodes ≠ [] → stagewiseClause S c h (run k) (run (k + 1))

namespace IsAlgorithm

/-- The initial active-node list of a certified run is the singleton list containing the
root relaxation `P₀`. -/
@[simp] theorem initialActiveNodes
    {n m : ℕ}
    {S : Set (MixedRealPoint n m)}
    {P₀ : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {L₀ : WithBot ℝ}
    {incumbent₀ : Option (MixedRealPoint n m)}
    {run : ℕ → State n m}
    (hAlgorithm : IsAlgorithm S P₀ c h L₀ incumbent₀ run) :
    (run 0).activeNodes = [P₀] := by
  simp [hAlgorithm.initialRun]

/-- The lower bound at stage zero of a certified run is the prescribed starting bound `L₀`. -/
@[simp] theorem initialLowerBound
    {n m : ℕ}
    {S : Set (MixedRealPoint n m)}
    {P₀ : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {L₀ : WithBot ℝ}
    {incumbent₀ : Option (MixedRealPoint n m)}
    {run : ℕ → State n m}
    (hAlgorithm : IsAlgorithm S P₀ c h L₀ incumbent₀ run) :
    (run 0).lowerBound = L₀ := by
  simp [hAlgorithm.initialRun]

/-- The optional incumbent stored at stage zero of a certified run is the prescribed
starting incumbent `incumbent₀`. -/
@[simp] theorem initialIncumbent_eq
    {n m : ℕ}
    {S : Set (MixedRealPoint n m)}
    {P₀ : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {L₀ : WithBot ℝ}
    {incumbent₀ : Option (MixedRealPoint n m)}
    {run : ℕ → State n m}
    (hAlgorithm : IsAlgorithm S P₀ c h L₀ incumbent₀ run) :
    (run 0).incumbent = incumbent₀ := by
  simp [hAlgorithm.initialRun]

/-- The stage-zero invariant of a certified run gives the incumbent specification for
the prescribed starting lower bound `L₀` and optional incumbent `incumbent₀`. -/
theorem initialIncumbent
    {n m : ℕ}
    {S : Set (MixedRealPoint n m)}
    {P₀ : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {L₀ : WithBot ℝ}
    {incumbent₀ : Option (MixedRealPoint n m)}
    {run : ℕ → State n m}
    (hAlgorithm : IsAlgorithm S P₀ c h L₀ incumbent₀ run) :
    incumbentSpec S c h L₀ incumbent₀ := by
  rw [← hAlgorithm.initialLowerBound, ← hAlgorithm.initialIncumbent_eq]
  exact hAlgorithm.incumbentInvariant 0

end IsAlgorithm

/-- Certify a branch-and-bound run from the feasible-set containments, initialization,
all-stage incumbent invariant, and transitions at states with active nodes. -/
def IsAlgorithm.ofClauses
    {n m : ℕ}
    {S : Set (MixedRealPoint n m)}
    {P₀ : Set (MixedRealPoint n m)}
    {c : Fin n → ℝ}
    {h : Fin m → ℝ}
    {L₀ : WithBot ℝ}
    {incumbent₀ : Option (MixedRealPoint n m)}
    {run : ℕ → State n m}
    (h_subsetLattice : S ⊆ mixed_integer_lattice n m)
    (h_subsetRoot : S ⊆ P₀)
    (h_initialRun : run 0 = initial P₀ L₀ incumbent₀)
    (h_incumbentInvariant : ∀ k, incumbentSpec S c h (run k).lowerBound (run k).incumbent)
    (h_stagewiseStep :
      ∀ k, (run k).activeNodes ≠ [] → stagewiseClause S c h (run k) (run (k + 1))) :
    IsAlgorithm S P₀ c h L₀ incumbent₀ run where
  subsetLattice := h_subsetLattice
  subsetRoot := h_subsetRoot
  initialRun := h_initialRun
  incumbentInvariant := h_incumbentInvariant
  stagewiseStep := h_stagewiseStep

/-- A branch-and-bound run satisfies `IsAlgorithm` exactly when the feasible set lies in
the mixed-integer lattice and root relaxation, the run has the prescribed initial state,
the incumbent specification holds at every stage, and each state with active nodes
satisfies the stagewise transition relation with its successor. -/
theorem isAlgorithm_iff
    {n m : ℕ}
    (S : Set (MixedRealPoint n m))
    (P₀ : Set (MixedRealPoint n m))
    (c : Fin n → ℝ)
    (h : Fin m → ℝ)
    (L₀ : WithBot ℝ)
    (incumbent₀ : Option (MixedRealPoint n m))
    (run : ℕ → State n m) :
    IsAlgorithm S P₀ c h L₀ incumbent₀ run ↔
      S ⊆ mixed_integer_lattice n m ∧
        S ⊆ P₀ ∧
        run 0 = initial P₀ L₀ incumbent₀ ∧
        (∀ k, incumbentSpec S c h (run k).lowerBound (run k).incumbent) ∧
        (∀ k, (run k).activeNodes ≠ [] → stagewiseClause S c h (run k) (run (k + 1))) := by
  constructor
  · intro hAlgorithm
    exact ⟨hAlgorithm.subsetLattice, hAlgorithm.subsetRoot, hAlgorithm.initialRun,
      hAlgorithm.incumbentInvariant, hAlgorithm.stagewiseStep⟩
  · rintro ⟨h_subsetLattice, h_subsetRoot, h_initialRun, h_incumbentInvariant, h_stagewiseStep⟩
    exact IsAlgorithm.ofClauses h_subsetLattice h_subsetRoot h_initialRun h_incumbentInvariant
      h_stagewiseStep

end MilpBranchAndBound
