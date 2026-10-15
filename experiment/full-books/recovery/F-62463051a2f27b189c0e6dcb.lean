import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section05
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_62463051a2f27b189c0e6dcb



section Chap02
section Section05

universe u

/-  Definition 2.12: A topological space is a pair `(X, O)` consisting of a set `X` and a collection
`O` subset `2^X` such that (1) the empty set and `X` are in `O`, (2) finite intersections of members of
`O` are in `O`, and (3) arbitrary unions of members of `O` are in `O`; the members of `O` are
called open sets and `O` is called a topology on `X`. In Lean we bundle this as a type equipped with a
`TopologicalSpace` structure. -/

abbrev recovered_0 : Type (u + 1) :=
  Σ X : Type u, TopologicalSpace X

/-  Definition 2.13: A set `U ⊆ X` is a neighborhood of `x` in a topological space if `U` is open
and `x ∈ U`. -/

example : @recovered_0 = @_root_.TopologicalSpacePair := rfl
#print axioms recovered_0

def recovered_1 {X : Type u} [TopologicalSpace X] (x : X) (U : Set X) : Prop :=
  IsOpen U ∧ x ∈ U

/-  Definition 2.14: [Topological convergence] Let `(X, 𝓕)` be a topological space, let `m ∈ ℤ`,
and let `(x^{(n)})_{n=m}^{∞}` be a sequence in `X`. For `x ∈ X`, the sequence converges to `x` iff
for every neighborhood `V` of `x` there exists an integer `N ≥ m` such that `x^{(n)} ∈ V` for all
integers `n ≥ N`. -/

example : @recovered_1 = @_root_.IsNeighborhood := rfl
#print axioms recovered_1

def recovered_2 {X : Type u} [TopologicalSpace X] (m : ℤ) (xseq : ℤ → X) (x : X) :
    Prop :=
  ∀ V : Set X, IsNeighborhood x V → ∃ N ≥ m, ∀ n ≥ N, xseq n ∈ V

/-  Definition 2.15: [Interior point, exterior point, boundary point] Let `(X, 𝓕)` be a
topological space, let `E ⊆ X`, and let `x0 ∈ X`. (1) `x0` is an interior point of `E` iff there
exists a neighborhood `V` of `x0` with `V ⊆ E`. (2) `x0` is an exterior point of `E` iff there
exists a neighborhood `V` of `x0` with `V ∩ E = ∅`. (3) `x0` is a boundary point of `E` iff it is
neither interior nor exterior; equivalently, for every neighborhood `V` of `x0`, both `V ∩ E ≠ ∅`
and `V ∩ (X \ E) ≠ ∅`. -/

example : @recovered_2 = @_root_.TopologicalConvergesFrom := rfl
#print axioms recovered_2

def recovered_3 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ⊆ E

/-  A point is an exterior point of `E` if some neighborhood of it misses `E`. -/

example : @recovered_3 = @_root_.IsInteriorPointTopological := rfl
#print axioms recovered_3

def recovered_4 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ∩ E = ∅

/-  A point is a boundary point of `E` if it is neither interior nor exterior. -/

example : @recovered_4 = @_root_.IsExteriorPointTopological := rfl
#print axioms recovered_4

def recovered_5 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ¬ IsInteriorPointTopological E x0 ∧ ¬ IsExteriorPointTopological E x0

/-  A point is adherent to `E` if every neighborhood containing an open neighborhood of it meets `E`.
-/

example : @recovered_5 = @_root_.IsBoundaryPointTopological := rfl
#print axioms recovered_5

def recovered_6 {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) : Prop :=
  ∀ V : Set X, (∃ U : Set X, IsNeighborhood x0 U ∧ U ⊆ V) → (V ∩ E).Nonempty

/-  Definition 2.16 (Closure point): Let `(X, 𝓕)` be a topological space and `E ⊆ X`. (1) A point
`x0 ∈ X` is an adherent point of `E` iff for every neighborhood `V` of `x0` (i.e., `V` contains an
open set containing `x0`), one has `V ∩ E ≠ ∅`. (2) The closure `\overline{E}` is the set of all
adherent points of `E`: `\overline{E} = {x ∈ X : for every neighborhood V of x, V ∩ E ≠ ∅}`. -/

example : @recovered_6 = @_root_.IsAdherentPointTopological := rfl
#print axioms recovered_6

def recovered_7 {X : Type u} [TopologicalSpace X] (E : Set X) : Set X :=
  {x | IsAdherentPointTopological E x}

/-  Definition 2.17: Let `(X, 𝓕)` be a topological space and `K ⊆ X`. The set `K` is closed iff
its complement `X \ K` is open (i.e. `X \ K ∈ 𝓕`). -/

example : @recovered_7 = @_root_.closureSetTopological := rfl
#print axioms recovered_7

abbrev recovered_8 {X : Type u} [TopologicalSpace X] (K : Set X) : Prop :=
  IsClosed K

/-  Definition 2.18: [Relative topology] Let `(X, 𝓕)` be a topological space and `Y ⊆ X`. Define
`𝓕_Y := {V ∩ Y : V ∈ 𝓕}`; this collection is the relative (subspace) topology on `Y`, and the
pair `(Y, 𝓕_Y)` is a topological subspace of `(X, 𝓕)`. -/

example : @recovered_8 = @_root_.IsClosed := rfl
#print axioms recovered_8

def recovered_9 {X : Type u} [TopologicalSpace X] (Y : Set X) : Set (Set X) :=
  {U : Set X | ∃ V : Set X, IsOpen V ∧ U = V ∩ Y}

/-  Definition 2.19: (Continuous functions) Let `(X, 𝓕_X)` and `(Y, 𝓕_Y)` be topological spaces
and let `f : X → Y`. For `x0 ∈ X`, the function `f` is continuous at `x0` iff for every
neighborhood `V` of `f x0` there exists a neighborhood `U` of `x0` such that `f '' U ⊆ V`.
The function `f` is continuous iff it is continuous at every point `x ∈ X`. -/

example : @recovered_9 = @_root_.relativeTopology := rfl
#print axioms recovered_9

def recovered_10 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) : Prop :=
  ∀ V : Set Y, IsNeighborhood (f x0) V → ∃ U : Set X, IsNeighborhood x0 U ∧ f '' U ⊆ V

/-  A function is continuous if it is continuous at every point. -/

example : @recovered_10 = @_root_.IsContinuousAtTopological := rfl
#print axioms recovered_10

def recovered_11 {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAtTopological f x

/-  Definition 2.20: (1) A topological space is compact if every open cover has a finite subcover.
(2) A subset `Y ⊆ X` is compact if the subspace topology on `Y` is compact; in Lean we use
`IsCompact Y`, and the space is compact iff `IsCompact (Set.univ : Set X)`. -/

example : @recovered_11 = @_root_.IsContinuousTopological := rfl
#print axioms recovered_11

abbrev recovered_12 {X : Type u} [TopologicalSpace X] (Y : Set X) : Prop :=
  IsCompact Y

/-  A topological space is compact if its underlying set is compact. -/

example : @recovered_12 = @_root_.IsCompact := rfl
#print axioms recovered_12
abbrev IsCompactTopological := @recovered_12

abbrev recovered_13 {X : Type u} [TopologicalSpace X] : Prop :=
  IsCompactTopological (Set.univ : Set X)

/-  Definition 2.22 (Hausdorff topological space): A topological space is Hausdorff if for any
distinct points `x, y` there exist neighborhoods `V` of `x` and `W` of `y` with `V ∩ W = ∅`. -/

example : @recovered_13 = @_root_.CompactSpace := by
  funext X inst
  apply propext
  constructor
  · intro h
    exact ⟨h⟩
  · intro h
    exact h.isCompact_univ
#print axioms recovered_13

abbrev recovered_14 (X : Type u) [TopologicalSpace X] : Prop :=
  T2Space X

/-  Definition 2.23: [Order topology] Let `(X, ≤)` be a totally ordered set. A set `V ⊆ X` is open
if for every `x ∈ V` there exists a set `I` with `x ∈ I ⊆ V`, where `I` is an interval
`{y : X | a < y ∧ y < b}`, a ray `{y : X | a < y}` or `{y : X | y < b}`, or the whole space `X`;
the collection of such open sets defines the order topology on `X`. -/

example : @recovered_14 = @_root_.T2Space := rfl
#print axioms recovered_14

abbrev recovered_15 (X : Type u) [LinearOrder X] : TopologicalSpace X :=
  Preorder.topology X

/-  Definition 2.24 (Cofinite topology): Let `X` be a set and define
`𝓕 := {E ⊆ X | E = ∅ or X \ E` is finite}. The pair `(X, 𝓕)` is called the cofinite topology on
`X`. In Lean this is the `TopologicalSpace` structure induced by the `CofiniteTopology` type
synonym. -/

example : @recovered_15 = (fun (X : Type u) [LinearOrder X] => Preorder.topology X) := rfl
#print axioms recovered_15

abbrev recovered_16 (X : Type u) : TopologicalSpace X :=
  TopologicalSpace.cofinite

/-  A set is cocountable-open if it is empty or its complement is countable. -/

example : @recovered_16 = @_root_.TopologicalSpace.cofinite := rfl
#print axioms recovered_16

def recovered_17 (X : Type u) (E : Set X) : Prop :=
  E = ∅ ∨ (Set.univ \ E).Countable

/-  The whole space is cocountable-open. -/

example : @recovered_17 = @_root_.IsCocountableOpen := rfl
#print axioms recovered_17

lemma recovered_18 (X : Type u) : IsCocountableOpen X (Set.univ : Set X) := by
  first
  | exact _root_.cocountable_isOpen_univ
  | solve | apply _root_.cocountable_isOpen_univ <;> assumption

#print axioms recovered_18

lemma recovered_19 (X : Type u) (s t : Set X) :
    IsCocountableOpen X s → IsCocountableOpen X t → IsCocountableOpen X (s ∩ t) := by
  first
  | exact _root_.cocountable_isOpen_inter
  | solve | apply _root_.cocountable_isOpen_inter <;> assumption

#print axioms recovered_19

lemma recovered_20 (X : Type u) (S : Set (Set X)) :
    (∀ t ∈ S, IsCocountableOpen X t) → IsCocountableOpen X (⋃₀ S) := by
  first
  | exact _root_.cocountable_isOpen_sUnion
  | solve | apply _root_.cocountable_isOpen_sUnion <;> assumption

#print axioms recovered_20

@[reducible] def recovered_21 (X : Type u) : TopologicalSpace X :=
  { IsOpen := IsCocountableOpen X
    isOpen_univ := cocountable_isOpen_univ X
    isOpen_inter := cocountable_isOpen_inter X
    isOpen_sUnion := cocountable_isOpen_sUnion X }

/-  Proposition 2.23: In a metric space, the open ball `Metric.ball x r` with `r > 0` is a
neighborhood of `x`. -/

example : @recovered_21 = @_root_.cocountableTopology := rfl
#print axioms recovered_21

theorem recovered_22 {X : Type u} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    IsNeighborhood x (Metric.ball x r) := by
  first
  | exact _root_.metric_ball_isNeighborhood
  | solve | apply _root_.metric_ball_isNeighborhood <;> assumption

#print axioms recovered_22

theorem recovered_23
    (x : ℕ → ℝ) :
    (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊤ : EReal)) ↔
        Filter.liminf (fun n => (x n : EReal)) Filter.atTop = (⊤ : EReal)) ∧
      (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊥ : EReal)) ↔
        Filter.limsup (fun n => (x n : EReal)) Filter.atTop = (⊥ : EReal)) := by
  first
  | exact _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot
  | solve | apply _root_.tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot <;> assumption

#print axioms recovered_23

theorem recovered_24 (X : Type u) :
    ∃ T : TopologicalSpace X, ∀ U : Set X, @IsOpen X T U ↔ U = ∅ ∨ U = Set.univ := by
  first
  | exact _root_.exists_topology_only_empty_univ
  | solve | apply _root_.exists_topology_only_empty_univ <;> assumption

#print axioms recovered_24

abbrev recovered_25 (X : Type u) [TopologicalSpace X] : Prop :=
  FirstCountableTopology X


example : @recovered_25 = @_root_.FirstCountableTopology := rfl
#print axioms recovered_25
end Section05
end Chap02



end Recovery_F_62463051a2f27b189c0e6dcb
