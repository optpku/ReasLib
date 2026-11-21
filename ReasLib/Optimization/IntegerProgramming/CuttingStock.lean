module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order

public section

open scoped BigOperators

namespace CuttingStock

/-- A roll-indexed cutting stock instance with stock width, item widths, item demands, and the
standard positivity and width-bound assumptions. -/
structure RollIndexed (m p : ℕ) where
  stockWidth : ℕ
  itemWidth : Fin m → ℕ
  demand : Fin m → ℕ
  stockWidth_pos : 0 < stockWidth
  itemWidth_pos : ∀ i, 0 < itemWidth i
  itemWidth_le_stockWidth : ∀ i, itemWidth i ≤ stockWidth

namespace RollIndexed

/-- Construct a roll-indexed cutting stock instance from its stock width, item widths, item
demands, and the standard positivity and width-bound assumptions. -/
def ofData
    {m p : ℕ}
    (stockWidth : ℕ)
    (itemWidth : Fin m → ℕ)
    (demand : Fin m → ℕ)
    (h_stockWidth_pos : 0 < stockWidth)
    (h_itemWidth_pos : ∀ i, 0 < itemWidth i)
    (h_itemWidth_le_stockWidth : ∀ i, itemWidth i ≤ stockWidth) :
    RollIndexed m p :=
  { stockWidth := stockWidth
    itemWidth := itemWidth
    demand := demand
    stockWidth_pos := h_stockWidth_pos
    itemWidth_pos := h_itemWidth_pos
    itemWidth_le_stockWidth := h_itemWidth_le_stockWidth }

/-- The feasible roll-use vectors and cut-count matrices `(y, z)` of `P`: every roll width
constraint, every demand-cover constraint, and the binary roll-use conditions must hold, while the
nonnegativity of `y` and `z` is intrinsic from `ℕ`. -/
def feasibleSet
    {m p : ℕ}
    (P : RollIndexed m p) :
    Set ((Fin p → ℕ) × Matrix (Fin m) (Fin p) ℕ) :=
  { yz |
      (∀ j : Fin p, ∑ i : Fin m, P.itemWidth i * yz.2 i j ≤ P.stockWidth * yz.1 j) ∧
      (∀ i : Fin m, P.demand i ≤ ∑ j : Fin p, yz.2 i j) ∧
      ∀ j : Fin p, yz.1 j = 0 ∨ yz.1 j = 1 }

/-- Membership in `P.feasibleSet` is exactly the conjunction of the displayed roll-width,
demand-cover, and binary roll-use constraints. -/
theorem mem_feasibleSet_iff
    {m p : ℕ}
    {P : RollIndexed m p}
    {yz : (Fin p → ℕ) × Matrix (Fin m) (Fin p) ℕ} :
    yz ∈ P.feasibleSet ↔
      (∀ j : Fin p, ∑ i : Fin m, P.itemWidth i * yz.2 i j ≤ P.stockWidth * yz.1 j) ∧
      (∀ i : Fin m, P.demand i ≤ ∑ j : Fin p, yz.2 i j) ∧
      ∀ j : Fin p, yz.1 j = 0 ∨ yz.1 j = 1 := by
  rfl

/-- A feasible roll-indexed solution satisfies the width inequality
`∑ i, P.itemWidth i * z i j ≤ P.stockWidth * y j` for every roll `j`. -/
theorem feasible_width_bound
    {m p : ℕ}
    {P : RollIndexed m p}
    {y : Fin p → ℕ}
    {z : Matrix (Fin m) (Fin p) ℕ}
    (hyz : (y, z) ∈ P.feasibleSet)
    (j : Fin p) :
    ∑ i : Fin m, P.itemWidth i * z i j ≤ P.stockWidth * y j := by
  exact (mem_feasibleSet_iff.mp hyz).1 j

/-- A feasible roll-indexed solution covers every item demand:
`P.demand i ≤ ∑ j, z i j`. -/
theorem feasible_demand_cover
    {m p : ℕ}
    {P : RollIndexed m p}
    {y : Fin p → ℕ}
    {z : Matrix (Fin m) (Fin p) ℕ}
    (hyz : (y, z) ∈ P.feasibleSet)
    (i : Fin m) :
    P.demand i ≤ ∑ j : Fin p, z i j := by
  exact (mem_feasibleSet_iff.mp hyz).2.1 i

/-- Every roll-use variable of a feasible roll-indexed solution is binary. -/
theorem feasible_roll_binary
    {m p : ℕ}
    {P : RollIndexed m p}
    {y : Fin p → ℕ}
    {z : Matrix (Fin m) (Fin p) ℕ}
    (hyz : (y, z) ∈ P.feasibleSet)
    (j : Fin p) :
    y j = 0 ∨ y j = 1 := by
  exact (mem_feasibleSet_iff.mp hyz).2.2 j

/-- The roll-indexed cutting stock objective value of `(y, z)` is the displayed sum
`∑ j, y j` of used rolls. -/
def objectiveValue
    {m p : ℕ}
    (P : RollIndexed m p) :
    ((Fin p → ℕ) × Matrix (Fin m) (Fin p) ℕ) → ℕ :=
  fun yz ↦
    let _ := P
    ∑ j : Fin p, yz.1 j

/-- Unfolding equation for `P.objectiveValue`. -/
theorem objectiveValue_def
    {m p : ℕ}
    (P : RollIndexed m p)
    (yz : (Fin p → ℕ) × Matrix (Fin m) (Fin p) ℕ) :
    P.objectiveValue yz = ∑ j : Fin p, yz.1 j := by
  rfl

/-- The objective values attained by feasible roll-indexed solutions of `P`. -/
def objectiveValues
    {m p : ℕ}
    (P : RollIndexed m p) :
    Set ℕ :=
  P.objectiveValue '' P.feasibleSet

/-- Foundation-level witness form for membership in `P.objectiveValues`. -/
theorem mem_objectiveValues_iff_exists_feasible
    {m p : ℕ}
    {P : RollIndexed m p}
    {r : ℕ} :
    r ∈ P.objectiveValues ↔
      ∃ y : Fin p → ℕ, ∃ z : Matrix (Fin m) (Fin p) ℕ,
        (y, z) ∈ P.feasibleSet ∧ P.objectiveValue (y, z) = r := by
  constructor
  · rintro ⟨⟨y, z⟩, hyz, hobj⟩
    exact ⟨y, z, hyz, hobj⟩
  · rintro ⟨y, z, hyz, hobj⟩
    exact ⟨(y, z), hyz, hobj⟩

end RollIndexed

variable {m : ℕ}

/-- The cutting patterns of width bound `W` for item widths `w` are the multiplicity
vectors whose total weighted width is at most `W`. -/
def patterns (W : ℕ) (w : Fin m → ℕ) : Set (Fin m → ℕ) :=
  {s | ∑ i, w i * s i ≤ W}

/-- Membership in `patterns W w` is equivalent to the defining weighted-width inequality. -/
theorem mem_patterns_iff
    (W : ℕ) (w : Fin m → ℕ) (s : Fin m → ℕ) :
    s ∈ patterns W w ↔ ∑ i, w i * s i ≤ W := by
  unfold patterns
  rfl

attribute [simp] mem_patterns_iff

/-- The zero multiplicity vector belongs to every width-bounded pattern set. -/
@[simp] lemma zero_mem_patterns (W : ℕ) (w : Fin m → ℕ) :
    (0 : Fin m → ℕ) ∈ patterns W w := by
  simp only [mem_patterns_iff, Pi.zero_apply, Nat.mul_zero, Finset.sum_const_zero, Nat.zero_le]

/-- Every width-bounded pattern set is nonempty. -/
lemma patterns_nonempty (W : ℕ) (w : Fin m → ℕ) : (patterns W w).Nonempty := by
  exact ⟨0, zero_mem_patterns W w⟩

/-- A vector is outside `patterns W w` exactly when its weighted width exceeds `W`. -/
@[simp] lemma not_mem_patterns_iff (W : ℕ) (w : Fin m → ℕ) (s : Fin m → ℕ) :
    s ∉ patterns W w ↔ W < ∑ i, w i * s i := by
  simp only [mem_patterns_iff, Nat.not_le]

/-- Increasing the width bound preserves pattern membership. -/
lemma mem_patterns_mono {W Wnext : ℕ} (h : W ≤ Wnext) {w : Fin m → ℕ} {s : Fin m → ℕ}
    (hs : s ∈ patterns W w) : s ∈ patterns Wnext w := by
  rw [mem_patterns_iff] at hs ⊢
  exact hs.trans h

/-- Increasing the width bound enlarges the pattern set. -/
lemma patterns_mono {W Wnext : ℕ} (h : W ≤ Wnext) (w : Fin m → ℕ) :
    patterns W w ⊆ patterns Wnext w := by
  intro s hs
  exact mem_patterns_mono h hs

/-- Coordinatewise smaller item widths enlarge the admissible pattern set. -/
lemma patterns_antitone_widths {W : ℕ} {w wnext : Fin m → ℕ} (h : ∀ i, w i ≤ wnext i) :
    patterns W wnext ⊆ patterns W w := by
  intro s hs
  rw [mem_patterns_iff] at hs ⊢
  refine (Finset.sum_le_sum ?_).trans hs
  intro i _
  exact Nat.mul_le_mul_right (s i) (h i)

/-- Decreasing every multiplicity preserves membership in a fixed pattern set. -/
lemma mem_patterns_of_le {W : ℕ} {w s t : Fin m → ℕ} (hst : ∀ i, s i ≤ t i)
    (ht : t ∈ patterns W w) : s ∈ patterns W w := by
  rw [mem_patterns_iff] at ht ⊢
  refine (Finset.sum_le_sum ?_).trans ht
  intro i _
  exact Nat.mul_le_mul_left (w i) (hst i)

/-- If every item width is zero, every multiplicity vector is a pattern. -/
@[simp] lemma patterns_zero_widths (W : ℕ) :
    patterns W (0 : Fin m → ℕ) = Set.univ := by
  ext s
  simp only [mem_patterns_iff, Pi.zero_apply, Nat.zero_mul, Finset.sum_const_zero,
    Nat.zero_le, Set.mem_univ]


variable {m : ℕ}

/-- The finitely supported integer pattern-count families indexed by `patterns W w`. -/
abbrev Assignment (W : ℕ) (w : Fin m → ℕ) : Type :=
  patterns W w →₀ ℕ

/-- A pattern-count family `x` is feasible when, for every item type `i`, the total number cut
across all used patterns is at least the demand `b i`. -/
def feasible
    (W : ℕ) (w b : Fin m → ℕ) (x : Assignment W w) : Prop :=
  ∀ i, b i ≤ x.sum (fun s n ↦ (s : Fin m → ℕ) i * n)

/-- Feasibility is equivalent to the family of demand-cover inequalities for every item type. -/
theorem feasible_iff
    {W : ℕ} {w b : Fin m → ℕ} {x : Assignment W w} :
    feasible W w b x ↔ ∀ i, b i ≤ x.sum (fun s n ↦ (s : Fin m → ℕ) i * n) := by
  -- Unfolding `feasible` leaves the displayed demand-cover inequalities unchanged.
  rfl

attribute [simp] feasible_iff

/-- Monotonicity of naturally weighted sums of finitely supported functions. -/
theorem weightedFinsuppSum_mono
    {ι : Type*} (weight : ι → ℕ) {x y : ι →₀ ℕ} (hxy : x ≤ y) :
    x.sum (fun i n ↦ weight i * n) ≤ y.sum (fun i n ↦ weight i * n) := by
  -- Multiplication by each natural weight is monotone and sends a zero coefficient to zero.
  classical
  exact Finsupp.sum_le_sum_index hxy
    (fun i _ ↦ monotone_mul_left_of_nonneg (Nat.zero_le (weight i)))
    (fun i _ ↦ Nat.mul_zero (weight i))

/-- Feasibility is preserved when pattern multiplicities increase pointwise. -/
theorem feasible_mono
    {W : ℕ} {w b : Fin m → ℕ} {x y : Assignment W w}
    (hxy : x ≤ y) (hx : feasible W w b x) : feasible W w b y := by
  -- Expose feasibility and compare each weighted demand-cover sum pointwise.
  rw [feasible_iff] at hx ⊢
  intro i
  exact (hx i).trans
    (weightedFinsuppSum_mono (fun s : patterns W w ↦ (s : Fin m → ℕ) i) hxy)

/-- Adding a pattern assignment preserves demand-cover feasibility. -/
theorem feasible_add_right
    {W : ℕ} {w b : Fin m → ℕ} (x y : Assignment W w) (hx : feasible W w b x) :
    feasible W w b (x + y) := by
  -- The original assignment is pointwise bounded by the assignment obtained after adding `y`.
  apply feasible_mono _ hx
  intro s
  exact Nat.le_add_right (x s) (y s)

/-- The zero assignment is feasible exactly for zero demand. -/
@[simp] theorem feasible_zero_iff
    {W : ℕ} {w b : Fin m → ℕ} :
    feasible W w b (0 : Assignment W w) ↔ ∀ i, b i = 0 := by
  -- Unfold feasibility, evaluate each empty weighted sum, and normalize the natural inequality.
  rw [feasible_iff]
  simp only [Finsupp.sum_zero_index, Nat.le_zero]

/-- The feasible set of the pattern-based cutting-stock formulation. -/
def feasibleSet
    (W : ℕ) (w b : Fin m → ℕ) : Set (Assignment W w) :=
  {x | feasible W w b x}

/-- Membership in `feasibleSet W w b` is exactly cutting-stock feasibility. -/
@[simp] theorem mem_feasibleSet_iff
    {W : ℕ} {w b : Fin m → ℕ} {x : Assignment W w} :
    x ∈ feasibleSet W w b ↔ feasible W w b x := by
  -- Membership in the defining set-builder reduces to its feasibility predicate.
  rfl

/-- The zero assignment belongs to the feasible set exactly for zero demand. -/
@[simp] theorem zero_mem_feasibleSet_iff
    {W : ℕ} {w b : Fin m → ℕ} :
    (0 : Assignment W w) ∈ feasibleSet W w b ↔ ∀ i, b i = 0 := by
  -- Reduce set membership to feasibility and use the established zero-assignment criterion.
  rw [mem_feasibleSet_iff, feasible_zero_iff]

/-- The feasible set is upward closed under pointwise assignment order. -/
theorem mem_feasibleSet_of_le
    {W : ℕ} {w b : Fin m → ℕ} {x y : Assignment W w}
    (hx : x ∈ feasibleSet W w b) (hxy : x ≤ y) : y ∈ feasibleSet W w b := by
  -- Translate membership to feasibility and apply its established monotonicity.
  rw [mem_feasibleSet_iff] at hx ⊢
  exact feasible_mono hxy hx

/-- Feasible-set membership is equivalent to all demand-cover inequalities. -/
@[simp] theorem mem_feasibleSet_iff_demand_covered
    {W : ℕ} {w b : Fin m → ℕ} {x : Assignment W w} :
    x ∈ feasibleSet W w b ↔
      ∀ i, b i ≤ x.sum (fun s n ↦ (s : Fin m → ℕ) i * n) := by
  -- Pass from set membership to feasibility, then expose its defining inequalities.
  rw [mem_feasibleSet_iff, feasible_iff]

/-- The pattern-based cutting-stock objective counts the total number of rolls used by the
finitely supported pattern-count family `x`. -/
def objective
    {W : ℕ} {w : Fin m → ℕ} (x : Assignment W w) : ℕ :=
  x.sum (fun _ n ↦ n)

/-- The objective `objective x` is the sum of the pattern multiplicities appearing in `x`. -/
@[simp] theorem objective_eq_sum
    {W : ℕ} {w : Fin m → ℕ} (x : Assignment W w) :
    objective x = x.sum (fun _ n ↦ n) := by
  -- Unfolding `objective` leaves precisely the displayed finitely supported sum.
  rfl

/-- The zero pattern-count family has objective value zero. -/
@[simp] theorem objective_zero
    {W : ℕ} {w : Fin m → ℕ} :
    objective (0 : Assignment W w) = 0 := by
  -- Reduce the objective to the empty finitely supported sum.
  simp only [objective, Finsupp.sum_zero_index]

/-- A singleton assignment uses exactly its recorded number of rolls. -/
@[simp] theorem objective_single
    {W : ℕ} {w : Fin m → ℕ} (s : patterns W w) (n : ℕ) :
    objective (Finsupp.single s n) = n := by
  -- Reduce the objective to the sole nonzero pattern multiplicity.
  simp only [objective, Finsupp.sum_single_index]

/-- The roll-count objective is additive on assignments. -/
@[simp] theorem objective_add
    {W : ℕ} {w : Fin m → ℕ} (x y : Assignment W w) :
    objective (x + y) = objective x + objective y := by
  -- Distribute the finitely supported sum over addition of assignments.
  classical
  simp only [objective]
  rw [Finsupp.sum_add_index' (h_zero := fun _ ↦ by simp)
      (h_add := fun _ a b ↦ by simp)]

/-- The roll-count objective is monotone under pointwise assignment order. -/
theorem objective_mono
    {W : ℕ} {w : Fin m → ℕ} {x y : Assignment W w} (hxy : x ≤ y) :
    objective x ≤ objective y := by
  -- Regard the objective as a weighted sum with every pattern assigned unit weight.
  simpa only [objective, one_mul] using
    (weightedFinsuppSum_mono (fun _ : patterns W w ↦ 1) hxy)

/-- The roll-count objective packaged as an additive monoid homomorphism. -/
def objectiveAddMonoidHom
    {W : ℕ} {w : Fin m → ℕ} : Assignment W w →+ ℕ :=
  -- Package the established zero and addition computations into the canonical additive API.
  { toFun := objective
    map_zero' := objective_zero
    map_add' := objective_add }

/-- The bundled objective homomorphism evaluates to the roll-count objective. -/
@[simp] theorem objectiveAddMonoidHom_apply
    {W : ℕ} {w : Fin m → ℕ} (x : Assignment W w) :
    objectiveAddMonoidHom x = objective x := by
  -- The bundled homomorphism has `objective` as its underlying function.
  rfl

/-- Natural scalar multiplication scales the roll-count objective. -/
@[simp] theorem objective_nsmul
    {W : ℕ} {w : Fin m → ℕ} (n : ℕ) (x : Assignment W w) :
    objective (n • x) = n * objective x := by
  -- Induct on the number of repeated additions, using the zero and additive computations.
  induction n with
  | zero =>
      simp only [zero_nsmul, objective_zero, zero_mul]
  | succ n inductionHypothesis =>
      rw [succ_nsmul, objective_add, inductionHypothesis, Nat.succ_mul]

/-- The roll-count objective preserves finite sums of assignments. -/
@[simp] theorem objective_finset_sum
    {W : ℕ} {w : Fin m → ℕ} {ι : Type*} (s : Finset ι) (f : ι → Assignment W w) :
    objective (s.sum f) = s.sum (fun i ↦ objective (f i)) := by
  -- Apply the generic finite-sum law to the bundled objective homomorphism.
  simpa only [objectiveAddMonoidHom_apply] using
    (map_sum objectiveAddMonoidHom f s)

end CuttingStock
