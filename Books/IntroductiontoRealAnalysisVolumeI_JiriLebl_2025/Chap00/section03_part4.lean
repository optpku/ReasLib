module

public import ReasLib.Logic.Relation
public import ReasLib.NumberTheory.Rational.Quotient
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
variable (A : Set α)

/- Definition 0.3.19: For a set `A`, a binary relation on `A` is a subset `R ⊆ A × A`
of ordered pairs where the relation is said to hold; we write `a R b` instead of
`(a, b) ∈ R`. -/
#check (Set (Subtype A × Subtype A) : Type u)

/- The book's binary relations on a set `A` correspond to mathlib relations on the
subtype of `A`. Currying evaluates membership of `(x, y)`; its inverse forms the set
of pairs satisfying the predicate. -/
#check (Equiv.curry (Subtype A) (Subtype A) Prop :
  Set (Subtype A × Subtype A) ≃ (Subtype A → Subtype A → Prop))

/-- Example 0.3.20: On the finite set `A = {1,2,3}` the relation `<` corresponds to the
set of pairs `{(1,2), (1,3), (2,3)}`, so `1 < 2` holds but `3 < 1` does not. The relation
`=` is given by `{(1,1), (2,2), (3,3)}`. Any subset of `A × A` is a relation; for example
`† = {(1,2), (2,1), (2,3), (3,1)}` satisfies `1 † 2` and `3 † 1` but not `1 † 3`. -/
def finiteExampleSet : Set ℕ := {x | x = 1 ∨ x = 2 ∨ x = 3}

def exampleLtRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (1, 3) ∨ p = (2, 3)}

def exampleEqRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 1) ∨ p = (2, 2) ∨ p = (3, 3)}

def daggerRelationPairs : Set (ℕ × ℕ) :=
  {p | p = (1, 2) ∨ p = (2, 1) ∨ p = (2, 3) ∨ p = (3, 1)}

theorem example_relation_membership :
    (1, 2) ∈ exampleLtRelationPairs ∧ (3, 1) ∉ exampleLtRelationPairs ∧
      (1, 1) ∈ exampleEqRelationPairs ∧ (3, 3) ∈ exampleEqRelationPairs ∧
        (1, 2) ∈ daggerRelationPairs ∧ (3, 1) ∈ daggerRelationPairs ∧
          (1, 3) ∉ daggerRelationPairs := by
  constructor
  · simp [exampleLtRelationPairs]
  constructor
  · simp [exampleLtRelationPairs]
  constructor
  · simp [exampleEqRelationPairs]
  constructor
  · simp [exampleEqRelationPairs]
  constructor
  · simp [daggerRelationPairs]
  constructor
  · simp [daggerRelationPairs]
  · simp [daggerRelationPairs]

variable (R : Subtype A → Subtype A → Prop)

/- Definition 0.3.21: A relation `R` on a set `A` is (i) reflexive if `a R a` for all
`a ∈ A`; (ii) symmetric if `a R b` implies `b R a`; (iii) transitive if `a R b` and
`b R c` imply `a R c`. A relation that is reflexive, symmetric, and transitive is an
equivalence relation. -/
#check (Reflexive : (Subtype A → Subtype A → Prop) → Prop)

/- The book's reflexive relation on `A` is mathlib's `Reflexive` predicate on the
underlying relation on `Subtype A`. -/
#check (Iff.rfl : Reflexive R ↔ Reflexive R)

/- The book's symmetric relation on `A` is mathlib's `Symmetric` predicate on the
underlying relation on `Subtype A`. -/
#check (Symmetric : (Subtype A → Subtype A → Prop) → Prop)
#check (Iff.rfl : Symmetric R ↔ Symmetric R)

/- The book's transitive relation on `A` is mathlib's `Transitive` predicate on the
underlying relation on `Subtype A`. -/
#check (Transitive : (Subtype A → Subtype A → Prop) → Prop)
#check (Iff.rfl : Transitive R ↔ Transitive R)

/- The book's notion of equivalence relation collects reflexivity, symmetry, and
transitivity. -/
#check (Equivalence : (Subtype A → Subtype A → Prop) → Prop)

/- The book's equivalence relations on `A` coincide with mathlib's `Equivalence`
structure for relations on `Subtype A`. -/
#check (ReasLib.Relation.equivalence_iff R :
  (Reflexive R ∧ Symmetric R ∧ Transitive R) ↔ Equivalence R)

/-- Example 0.3.22: On `A = {1,2,3}`, the usual `<` is transitive but neither reflexive
nor symmetric. The relation `≤` (restricted to `A`) given by
`{(1,1),(1,2),(1,3),(2,2),(2,3),(3,3)}` is reflexive and transitive but not symmetric.
The relation `⋆` with pairs `{(1,1),(1,2),(2,1),(2,2),(3,3)}` is an equivalence relation. -/
def exampleRelationLtOnA : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 < y.1

def exampleRelationLeOnA : Subtype finiteExampleSet → Subtype finiteExampleSet → Prop :=
  fun x y => x.1 ≤ y.1

def exampleStarRelation (x y : Subtype finiteExampleSet) : Prop :=
  (x.1 ≤ 2 ∧ y.1 ≤ 2) ∨ (x.1 = 3 ∧ y.1 = 3)

/-- Any element of `finiteExampleSet` is at most `2` or equal to `3`. -/
lemma finiteExampleSet_le2_or_eq3 (x : Subtype finiteExampleSet) :
    x.1 ≤ 2 ∨ x.1 = 3 := by
  rcases x.property with hx | hx | hx
  · left; nlinarith [hx]
  · left; nlinarith [hx]
  · right; exact hx

theorem exampleRelationLt_properties :
    Transitive exampleRelationLtOnA ∧ ¬ Reflexive exampleRelationLtOnA ∧
      ¬ Symmetric exampleRelationLtOnA := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hxy hyz
    exact lt_trans hxy hyz
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h1 := h ⟨1, h1mem⟩
    exact (lt_irrefl _ h1)
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h2mem : finiteExampleSet 2 := by
      right; left; rfl
    have h12 :
        exampleRelationLtOnA ⟨1, h1mem⟩ ⟨2, h2mem⟩ := by
      simp [exampleRelationLtOnA]
    have h21 : (2 : ℕ) < 1 := h h12
    have : ¬ (2 : ℕ) < 1 := by decide
    exact this h21

theorem exampleRelationLe_properties :
    Reflexive exampleRelationLeOnA ∧ Transitive exampleRelationLeOnA ∧
      ¬ Symmetric exampleRelationLeOnA := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [exampleRelationLeOnA]
  · intro x y z hxy hyz
    exact le_trans hxy hyz
  · intro h
    have h1mem : finiteExampleSet 1 := by
      left; rfl
    have h2mem : finiteExampleSet 2 := by
      right; left; rfl
    have h12 :
        exampleRelationLeOnA ⟨1, h1mem⟩ ⟨2, h2mem⟩ := by
      simp [exampleRelationLeOnA]
    have h21 : (2 : ℕ) ≤ 1 := h h12
    have : ¬ (2 : ℕ) ≤ 1 := by decide
    exact this h21

theorem exampleStarRelation_equivalence : Equivalence exampleStarRelation := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases finiteExampleSet_le2_or_eq3 x with hx | hx
    · left; exact ⟨hx, hx⟩
    · right; exact ⟨hx, hx⟩
  · intro x y hxy
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · left; exact ⟨hy, hx⟩
    · right; exact ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with ⟨hx2, hy2⟩ | ⟨hx3, hy3⟩
    · rcases hyz with ⟨hy2', hz2⟩ | ⟨hy3', hz3⟩
      · left; exact ⟨hx2, hz2⟩
      · have : False := by
          have hnot : ¬ (3 : ℕ) ≤ 2 := by decide
          exact hnot (by simp [hy3'] at hy2)
        exact this.elim
    · rcases hyz with ⟨hy2', hz2⟩ | ⟨hy3', hz3⟩
      · have : False := by
          have hnot : ¬ (3 : ℕ) ≤ 2 := by decide
          exact hnot (by simp [hy3] at hy2')
        exact this.elim
      · right; exact ⟨hx3, hz3⟩

variable (hR : Equivalence R) (a b : Subtype A)

/- Definition 0.3.23: For a set `A` with an equivalence relation `R` and an element
`a ∈ A`, the equivalence class of `a`, denoted `[a]`, is the set `{ x ∈ A | a R x }`. -/
#check (setOf (R a) : Set (Subtype A))

/- The book's equivalence class agrees with the class coming from the `Setoid` built from
the equivalence relation `R` on `A`. -/
#check (Eq.refl (setOf (R a)) :
  setOf (R a) = {x : Subtype A | ({ r := R, iseqv := hR } : Setoid (Subtype A)).r a x})

/- Proposition 0.3.24: If `R` is an equivalence relation on `A`, then every `a ∈ A`
lies in exactly one equivalence class. Moreover, `a R b` if and only if `[a] = [b]`. -/
#check (ReasLib.Relation.equivalenceClass_unique R hR a :
  a ∈ setOf (R a) ∧
    ∀ b : Subtype A, a ∈ setOf (R b) → setOf (R b) = setOf (R a))

#check (ReasLib.Relation.related_iff_equivalenceClass_eq R hR a b :
  R a b ↔ setOf (R a) = setOf (R b))

/- Example 0.3.25: Rational numbers can be presented as equivalence classes of pairs
`(a, b)` with `a ∈ ℤ` and a positive `b ∈ ℕ` under the relation `(a, b) ∼ (c, d)` when
`a * d = b * c`. The class of `(a, b)` is typically written `a / b`. -/
#check (ReasLib.RatPair.quotientEquivRat : ReasLib.RatPair.Quotient ≃ ℚ)

#check (ReasLib.RatPair : Type)
#check (ReasLib.RatPair.Rel : ReasLib.RatPair → ReasLib.RatPair → Prop)
#check (ReasLib.RatPair.rel_equivalence : Equivalence ReasLib.RatPair.Rel)
#check (ReasLib.RatPair.setoid : Setoid ReasLib.RatPair)
#check (ReasLib.RatPair.Quotient : Type)
#check (ReasLib.RatPair.toRat : ReasLib.RatPair → ℚ)
#check (ReasLib.RatPair.rel_iff_toRat_eq : ∀ p q : ReasLib.RatPair,
  ReasLib.RatPair.Rel p q ↔ ReasLib.RatPair.toRat p = ReasLib.RatPair.toRat q)
#check (ReasLib.RatPair.toRat_mk : ∀ (a : ℤ) (b : ℕ) (hb : 0 < b),
  ReasLib.RatPair.toRat ⟨(a, b), hb⟩ = (a : ℚ) / (b : ℚ))
#check (ReasLib.RatPair.quotientEquivRat_mk : ∀ p : ReasLib.RatPair,
  ReasLib.RatPair.quotientEquivRat (Quot.mk ReasLib.RatPair.setoid p) = ReasLib.RatPair.toRat p)
#check (ReasLib.RatPair.quotientEquivRat_symm_apply : ∀ q : ℚ,
  ReasLib.RatPair.quotientEquivRat.symm q =
    Quot.mk ReasLib.RatPair.setoid ⟨(q.num, q.den), Rat.den_pos q⟩)

end Section03
end Chap00
