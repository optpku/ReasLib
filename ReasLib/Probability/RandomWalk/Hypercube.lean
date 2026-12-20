/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.Kernel.Period
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Kernel.Irreducible
public import ReasLib.Probability.PMF.Uniform
import ReasLib.Probability.Kernel.Matrix.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lazy walk on the Boolean hypercube

Vertices are Boolean strings of a fixed length, with an edge for each single
coordinate flip. Flipping precisely the coordinates where two vertices differ
gives a path between them.

In positive dimension, the lazy walk holds with the prescribed probability and
otherwise flips a uniformly chosen coordinate. The transition matrix is
symmetric and stochastic, the kernel is irreducible and aperiodic, and the
uniform distribution is invariant.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Hypercube

/-- The state space `{0,1}^N`, represented as Boolean-valued functions on `Fin N`. -/
abbrev Vertex (N : ℕ) : Type :=
  Fin N → Bool

/-- The vertex obtained from `x` by flipping the coordinate `i`. -/
@[expose] def flipAt {N : ℕ} (x : Vertex N) (i : Fin N) : Vertex N :=
  Function.update x i (!(x i))

/-- For `N > 0`, the transition matrix of the lazy random walk on
`{0,1}^N` places mass `ε` at the current vertex and mass `(1 - ε) / N` at each vertex obtained by
flipping exactly one coordinate. -/
@[expose] def lazyTransitionMatrix (N : ℕ) [NeZero N] (ε : Set.Ioo (0 : ℝ) 1) :
    Vertex N → Vertex N → ℝ≥0∞ :=
  fun x y ↦
    if y = x then
      ENNReal.ofReal (ε : ℝ)
    else
      ∑ i : Fin N,
        if y = flipAt x i then
          ENNReal.ofReal ((1 - (ε : ℝ)) / N)
        else
          0

/-- The uniform distribution on the finite hypercube `{0,1}^N`. -/
@[expose] def uniformDistribution (N : ℕ) : ProbabilityMeasure (Vertex N) :=
  ⟨(PMF.uniformOnFintype (Vertex N)).toMeasure, inferInstance⟩


section LazyHypercube

variable (N : ℕ) [NeZero N] (ε : Set.Ioo (0 : ℝ) 1)

/-- The canonical Markov-kernel view of the lazy hypercube transition matrix. -/
abbrev lazyKernel : Kernel (Vertex N) (Vertex N) :=
  discreteMatrixKernel (lazyTransitionMatrix N ε)

/-- Flipping the same hypercube coordinate twice returns to the
original vertex. -/
theorem flipAt_involutive (x : Vertex N) (i : Fin N) :
    flipAt (flipAt x i) i = x := by
  -- Proof comment: evaluate both sides coordinatewise; the updated coordinate is toggled twice,
  -- while every other coordinate is unchanged by both updates.
  ext j
  by_cases hji : j = i
  · subst hji
    simp [flipAt]
  · simp [flipAt, hji]

/-- Flipping a hypercube coordinate changes the state. -/
theorem flipAt_ne_self (x : Vertex N) (i : Fin N) :
    flipAt x i ≠ x := by
  -- Proof comment: compare the two states at the flipped coordinate `i`; equality would force a
  -- Boolean to equal its negation.
  intro h
  have hcoord : !(x i) = x i := by
    simpa [flipAt] using congrFun h i
  cases hxi : x i <;> simp [hxi] at hcoord

/-- A coordinate flip is determined by its index. -/
theorem flipAt_right_injective (x : Vertex N) :
    Function.Injective (fun i : Fin N ↦ flipAt x i) := by
  intro i j hij
  by_cases h : i = j
  · exact h
  · have hcoord : flipAt x i i = flipAt x j i := by
      simpa using congrFun hij i
    have htoggle : !(x i) = x i := by
      simpa [flipAt, Function.update_of_ne h] using hcoord
    cases hxi : x i <;> simp [hxi] at htoggle

/-- The Boolean cube graph, with an edge for each single-coordinate flip. -/
@[expose] def graph (N : ℕ) : SimpleGraph (Vertex N) where
  Adj x y := ∃ i : Fin N, y = flipAt x i
  symm := ⟨by
    intro x y hxy
    rcases hxy with ⟨i, rfl⟩
    have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact ⟨i, (@flipAt_involutive N hN x i).symm⟩⟩
  loopless := ⟨fun x ⟨i, hi⟩ ↦ by
    have hN : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact @flipAt_ne_self N hN x i hi.symm⟩

/-- A cube vertex is adjacent to another exactly when one coordinate flip takes it there. -/
theorem graph_adj_iff {n : ℕ} {x y : Vertex n} :
    (graph n).Adj x y ↔ ∃ i : Fin n, y = flipAt x i := Iff.rfl

/-- The all-false corner of the Boolean cube. -/
@[expose] def zeroVertex (N : ℕ) : Vertex N := fun _ ↦ false

/-- The all-true corner of the Boolean cube. -/
@[expose] def oneVertex (N : ℕ) : Vertex N := fun _ ↦ true

open scoped Classical in
/-- A sum supported on the neighbors of `x` equals the sum over its coordinate flips. -/
theorem sum_flipNeighbors {n : ℕ} {α : Type*} [AddCommMonoid α]
    (x : Vertex n) (F : Vertex n → α) :
    (∑ y : Vertex n, if (graph n).Adj x y then F y else 0) =
      ∑ i : Fin n, F (flipAt x i) := by
  let s : Finset (Vertex n) := Finset.univ.image (flipAt x)
  have hmem (y : Vertex n) : y ∈ s ↔ (graph n).Adj x y := by
    simp [s, graph_adj_iff, eq_comm]
  calc
    (∑ y : Vertex n, if (graph n).Adj x y then F y else 0) =
        ∑ y ∈ s, if (graph n).Adj x y then F y else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro y _ hy
      exact ite_eq_right (fun h ↦ hy ((hmem y).mpr h))
    _ = ∑ y ∈ s, F y := by
      apply Finset.sum_congr rfl
      intro y hy
      exact ite_eq_left ((hmem y).mp hy)
    _ = ∑ i : Fin n, F (flipAt x i) := by
      dsimp [s]
      rw [Finset.sum_image]
      intro i _ j _ hij
      have hn : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
      exact @flipAt_right_injective n hn x i j hij

/-- Flipping coordinate `i` is symmetric between source and target. -/
private theorem hypercubeFlipAt_eq_iff (x y : Vertex N) (i : Fin N) :
    y = flipAt x i ↔ x = flipAt y i := by
  constructor
  · intro h
    rw [h]
    exact (flipAt_involutive (N := N) x i).symm
  · intro h
    rw [h]
    exact (flipAt_involutive (N := N) y i).symm

/-- The lazy hypercube matrix is symmetric. -/
theorem lazyTransitionMatrix_symm (x y : Vertex N) :
    lazyTransitionMatrix N ε x y = lazyTransitionMatrix N ε y x := by
  by_cases hxy : y = x
  · subst hxy
    rfl
  · have hyx : x ≠ y := by simpa [eq_comm] using hxy
    -- Proof comment: off the diagonal, both entries are sums over the same flip indices, and
    -- `y = flipAt x i` is equivalent to `x = flipAt y i`.
    rw [lazyTransitionMatrix, lazyTransitionMatrix, ite_eq_right hxy, ite_eq_right hyx]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hyi : y = flipAt x i
    · have hxi : x = flipAt y i := (hypercubeFlipAt_eq_iff (N := N) x y i).mp hyi
      rw [ite_eq_left hyi, ite_eq_left hxi]
    · have hxi : ¬ x = flipAt y i := by
        intro hxi
        exact hyi ((hypercubeFlipAt_eq_iff (N := N) x y i).mpr hxi)
      rw [ite_eq_right hyi, ite_eq_right hxi]

/-- The ordered list of all hypercube coordinates. -/
private def hypercubeAllCoords : List (Fin N) :=
  List.finRange N

/-- Every coordinate belongs to `hypercubeAllCoords`. -/
private theorem hypercubeAllCoords_mem (i : Fin N) :
    i ∈ hypercubeAllCoords (N := N) := by
  simp [hypercubeAllCoords]

/-- The list of all coordinates has no repetitions. -/
private theorem hypercubeAllCoords_nodup :
    (hypercubeAllCoords (N := N)).Nodup := by
  simpa [hypercubeAllCoords] using List.nodup_finRange N

/-- Flip a prescribed list of coordinates from left to right. -/
private def hypercubeFlipList (x : Vertex N) : List (Fin N) → Vertex N
  | [] => x
  | i :: is => hypercubeFlipList (flipAt x i) is

/-- Along a nodup coordinate list, `hypercubeFlipList` toggles
exactly the listed coordinates. -/
private theorem hypercubeFlipList_apply_of_nodup {l : List (Fin N)}
    (hl : l.Nodup) (x : Vertex N) (j : Fin N) :
    hypercubeFlipList (N := N) x l j = if j ∈ l then !(x j) else x j := by
  induction l generalizing x j with
  | nil =>
      simp [hypercubeFlipList]
  | cons i is ih =>
      simp at hl
      by_cases hji : j = i
      · subst hji
        simpa [hypercubeFlipList, flipAt, hl.1] using
          ih hl.2 (flipAt x j) j
      · by_cases hj : j ∈ is
        · simpa [hypercubeFlipList, List.mem_cons, hji, hj, flipAt,
            Function.update_of_ne hji] using
            ih hl.2 (flipAt x i) j
        · simpa [hypercubeFlipList, List.mem_cons, hji, hj, flipAt,
            Function.update_of_ne hji] using
            ih hl.2 (flipAt x i) j

/-- The coordinates where two hypercube states differ. -/
private def hypercubeDifferingCoords (x y : Vertex N) : List (Fin N) :=
  (hypercubeAllCoords (N := N)).filter fun i ↦ x i ≠ y i

/-- Membership in `hypercubeDifferingCoords x y` is exactly
coordinate disagreement between `x` and `y`. -/
private theorem mem_hypercubeDifferingCoords (x y : Vertex N) (i : Fin N) :
    i ∈ hypercubeDifferingCoords (N := N) x y ↔ x i ≠ y i := by
  simp [hypercubeDifferingCoords, hypercubeAllCoords_mem (N := N) i]

/-- Flipping precisely the differing coordinates carries `x` to `y`.
-/
private theorem hypercubeFlipList_differingCoords_eq (x y : Vertex N) :
    hypercubeFlipList (N := N) x (hypercubeDifferingCoords (N := N) x y) = y := by
  ext j
  have hflip :=
    hypercubeFlipList_apply_of_nodup (N := N)
      (l := hypercubeDifferingCoords (N := N) x y)
      ((hypercubeAllCoords_nodup (N := N)).filter _) x j
  rw [hflip]
  by_cases hxy : x j = y j
  · have hj : j ∉ hypercubeDifferingCoords (N := N) x y := by
      simpa [mem_hypercubeDifferingCoords (N := N), hxy] using hxy
    simp [hj, hxy]
  · have hj : j ∈ hypercubeDifferingCoords (N := N) x y := by
      exact (mem_hypercubeDifferingCoords (N := N) x y j).2 hxy
    cases hxj : x j <;> cases hyj : y j <;> simp [hj, hxj, hyj] at hxy ⊢

/-- Any two cube vertices are joined by a walk that flips their differing coordinates. -/
theorem graph_preconnected (n : ℕ) : (graph n).Preconnected := by
  have reachable_flipList (x : Vertex n) (l : List (Fin n)) :
      (graph n).Reachable x (hypercubeFlipList (N := n) x l) := by
    induction l generalizing x with
    | nil => exact SimpleGraph.Reachable.refl x
    | cons i l ih =>
        have hedge : (graph n).Adj x (flipAt x i) := graph_adj_iff.mpr ⟨i, rfl⟩
        exact hedge.reachable.trans (ih (flipAt x i))
  intro x y
  cases n with
  | zero =>
      rw [Subsingleton.elim y x]
  | succ n =>
      simpa only [hypercubeFlipList_differingCoords_eq] using
        reachable_flipList x (hypercubeDifferingCoords (N := n + 1) x y)

/-- Every prescribed one-coordinate flip has positive singleton mass.
-/
private theorem hypercubeLazyKernel_singleton_pos_flip (x : Vertex N) (i : Fin N) :
    0 < (lazyKernel N ε) x ({flipAt x i} : Set (Vertex N)) := by
  have hweight_pos : 0 < ENNReal.ofReal ((1 - (ε : ℝ)) / N) := by
    apply ENNReal.ofReal_pos.mpr
    refine div_pos (sub_pos.mpr ε.2.2) ?_
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [discreteMatrixKernel_apply_singleton]
  simp_rw [lazyTransitionMatrix]
  rw [ite_eq_right (flipAt_ne_self (N := N) x i)]
  have hsum :
      ∑ j : Fin N,
        (if flipAt x i = flipAt x j then
          ENNReal.ofReal ((1 - (ε : ℝ)) / N)
        else 0) =
        ENNReal.ofReal ((1 - (ε : ℝ)) / N) := by
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun j : Fin N ↦
          if flipAt x i = flipAt x j then
            ENNReal.ofReal ((1 - (ε : ℝ)) / N)
          else 0)
        i (Finset.mem_univ _) (by
          intro j _ hji
          have hij : i ≠ j := by
            intro hij
            exact hji hij.symm
          have hneq : flipAt x i ≠ flipAt x j := by
            intro hijEq
            exact hij ((flipAt_right_injective (N := N) x hijEq))
          simp [hneq]))
  simpa [hsum] using hweight_pos

/-- The uniform hypercube law assigns constant singleton mass. -/
theorem uniformDistribution_apply_singleton (x : Vertex N) :
    (uniformDistribution N : Measure (Vertex N)) {x} =
      (Fintype.card (Vertex N) : ℝ≥0∞)⁻¹ := by
  -- Proof comment: unfold the uniform distribution and evaluate the underlying PMF on the
  -- singleton `{x}`.
  change ((PMF.uniformOnFintype (Vertex N)).toMeasure) {x} =
    (Fintype.card (Vertex N) : ℝ≥0∞)⁻¹
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), PMF.uniformOnFintype_apply]

-- Proof sketch: for each fixed `x`, there are exactly `N` one-coordinate flips of `x`, each with
-- mass `(1 - ε) / N`, and together with the self-loop mass `ε` these contributions sum to `1`.
/-- The lazy hypercube transition matrix is stochastic. -/
theorem lazyTransitionMatrix_isStochastic :
    IsStochasticMatrix (lazyTransitionMatrix N ε) := by
  intro x
  -- Proof comment: the row sum splits into the holding contribution at `x` and the `N`
  -- single-coordinate flips, each with weight `((1 - ε) / N)`.
  have hstay :
      ∑ y : Vertex N, (if y = x then ENNReal.ofReal (ε : ℝ) else 0) =
        ENNReal.ofReal (ε : ℝ) := by
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun y : Vertex N ↦ if y = x then ENNReal.ofReal (ε : ℝ) else 0)
        x (Finset.mem_univ _) (by
          intro y _ hy
          simp [hy]))
  have hflipEntries :
      ∑ y : Vertex N,
        ∑ i : Fin N,
          (if y = flipAt x i then ENNReal.ofReal ((1 - (ε : ℝ)) / N) else 0) =
        ∑ i : Fin N, ENNReal.ofReal ((1 - (ε : ℝ)) / N) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simpa using
      (Finset.sum_eq_single_of_mem
        (f := fun y : Vertex N ↦
          if y = flipAt x i then ENNReal.ofReal ((1 - (ε : ℝ)) / N) else 0)
        (flipAt x i) (Finset.mem_univ _) (by
          intro y _ hy
          simp [hy]))
  have hflipMass :
      ∑ i : Fin N, ENNReal.ofReal ((1 - (ε : ℝ)) / N) =
        ENNReal.ofReal (1 - (ε : ℝ)) := by
    have hsumReal :
        ∑ i : Fin N, ((1 - (ε : ℝ)) / N : ℝ) = 1 - (ε : ℝ) := by
      have hN : (N : ℝ) ≠ 0 := by
        exact_mod_cast (NeZero.ne N)
      simp [Finset.sum_const, nsmul_eq_mul, hN]
      field_simp [hN]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · simpa [hsumReal]
    · intro i hi
      exact div_nonneg (sub_nonneg.mpr (le_of_lt ε.2.2)) (by positivity)
  rw [tsum_fintype]
  calc
    ∑ y : Vertex N, lazyTransitionMatrix N ε x y
      = ∑ z : Vertex N,
          ((if z = x then ENNReal.ofReal (ε : ℝ) else 0) +
            ∑ i : Fin N,
              if z = flipAt x i then
                ENNReal.ofReal ((1 - (ε : ℝ)) / N)
              else 0) := by
            refine Finset.sum_congr rfl ?_
            intro z hz
            by_cases hzx : z = x
            · subst hzx
              have hflipZero :
                  ∑ i : Fin N,
                    (if z = flipAt z i then
                      ENNReal.ofReal ((1 - (ε : ℝ)) / N)
                    else 0) = 0 := by
                refine Finset.sum_eq_zero ?_
                intro i hi
                have hneq : ¬ z = flipAt z i := by
                  intro h
                  exact flipAt_ne_self (N := N) z i h.symm
                simp [hneq]
              simp [lazyTransitionMatrix, hflipZero]
            · simp [lazyTransitionMatrix, hzx]
    _ = (∑ y : Vertex N, if y = x then ENNReal.ofReal (ε : ℝ) else 0) +
          ∑ y : Vertex N,
            ∑ i : Fin N,
              if y = flipAt x i then
                ENNReal.ofReal ((1 - (ε : ℝ)) / N)
              else 0 := by
            rw [Finset.sum_add_distrib]
    _ = ENNReal.ofReal (ε : ℝ) + ENNReal.ofReal (1 - (ε : ℝ)) := by
            rw [hstay, hflipEntries, hflipMass]
    _ = 1 := by
            rw [← ENNReal.ofReal_add]
            · norm_num
            · exact le_of_lt ε.2.1
            · exact sub_nonneg.mpr (le_of_lt ε.2.2)

/-- Every column of the lazy hypercube transition matrix has total
mass `1`. -/
private theorem hypercubeLazyTransitionMatrix_columnSum (y : Vertex N) :
    ∑ x : Vertex N, lazyTransitionMatrix N ε x y = 1 := by
  -- Proof comment: symmetry turns the column sum at `y` into the already-known row sum at `y`.
  calc
    ∑ x : Vertex N, lazyTransitionMatrix N ε x y =
        ∑ x : Vertex N, lazyTransitionMatrix N ε y x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [lazyTransitionMatrix_symm (N := N) (ε := ε) x y]
    _ = 1 := by
          simpa [tsum_fintype] using (lazyTransitionMatrix_isStochastic N ε y)

/-- The lazy hypercube kernel is Markov. -/
instance lazyKernel_isMarkovKernel :
    IsMarkovKernel (lazyKernel N ε) := by
  simpa [lazyKernel] using
    (discreteMatrixKernel_isMarkovKernel
      (lazyTransitionMatrix N ε)
      (lazyTransitionMatrix_isStochastic N ε))

/-- Following any prescribed flip list yields positive singleton mass
after the corresponding number of steps. -/
private theorem hypercubePositiveSingletonReachabilityOfList
    (x : Vertex N) (is : List (Fin N)) :
    ∃ n : ℕ,
      0 < ((lazyKernel N ε) ^ n) x
        ({hypercubeFlipList (N := N) x is} : Set (Vertex N)) := by
  induction is generalizing x with
  | nil =>
      -- Proof comment: the zero-step kernel is the identity kernel.
      refine ⟨0, ?_⟩
      rw [pow_zero]
      change 0 < (Kernel.id x) {x}
      simp [Kernel.id_apply]
  | cons i is ih =>
      rcases ih (x := flipAt x i) with ⟨n, hn⟩
      have hflip : 1 ∈ positiveTransitionStepSet (lazyKernel N ε) x (flipAt x i) := by
        rw [mem_positiveTransitionStepSet_iff, pow_one]
        exact hypercubeLazyKernel_singleton_pos_flip (N := N) (ε := ε) x i
      have htail : n ∈ positiveTransitionStepSet (lazyKernel N ε) (flipAt x i)
          (hypercubeFlipList (N := N) (flipAt x i) is) :=
        (mem_positiveTransitionStepSet_iff _ _ _ _).mpr hn
      have hpath := positiveTransitionStepSet_add_mem hflip htail
      rw [mem_positiveTransitionStepSet_iff] at hpath
      exact ⟨n + 1, by simpa only [Nat.add_comm 1 n, hypercubeFlipList] using hpath⟩

/-- Every pair of hypercube states is connected by positive singleton
mass after finitely many steps. -/
private theorem hypercubePositiveSingletonReachability (x y : Vertex N) :
    ∃ n : ℕ,
      0 < ((lazyKernel N ε) ^ n) x ({y} : Set (Vertex N)) := by
  rcases
      hypercubePositiveSingletonReachabilityOfList (N := N) (ε := ε) x
        (hypercubeDifferingCoords (N := N) x y) with
    ⟨n, hn⟩
  refine ⟨n, ?_⟩
  simpa [hypercubeFlipList_differingCoords_eq (N := N) x y] using hn

-- Proof sketch: every state has a one-step self-loop of probability `ε > 0`, so each state has a
-- positive return time `1`, which forces period `1`.
/-- The lazy random walk on the hypercube is aperiodic. -/
theorem lazyKernel_isAperiodic :
    IsAperiodic (lazyKernel N ε) := by
  intro x
  -- Proof comment: the one-step holding move has mass `ε > 0`, so `1` is a positive return time.
  have hself : 1 ∈ positiveTransitionStepSet (lazyKernel N ε) x x := by
    rw [mem_positiveTransitionStepSet_iff]
    have hselfMass : 0 < lazyKernel N ε x ({x} : Set (Vertex N)) := by
      rw [discreteMatrixKernel_apply_singleton, lazyTransitionMatrix, ite_eq_left rfl]
      exact ENNReal.ofReal_pos.mpr ε.2.1
    simpa [pow_one] using hselfMass
  exact Nat.dvd_one.mp
    (statePeriod_dvd_of_mem_positiveTransitionStepSet (lazyKernel N ε) x hself)

-- Proof sketch: if `x` and `y` differ in `k` coordinates, successively flip those coordinates.
-- Each prescribed flip has probability `(1 - ε) / N > 0`, so concatenating them gives a
-- positive-probability path from `x` to `y`.
/-- The lazy random walk on the hypercube is irreducible with respect to
counting measure. -/
instance lazyKernel_isIrreducible :
    Kernel.IsIrreducible (Measure.count : Measure (Vertex N)) (lazyKernel N ε) :=
  by
    classical
    refine ⟨?_⟩
    intro A hA hApos x
    obtain ⟨y, hyA⟩ : A.Nonempty := by
      exact MeasureTheory.nonempty_of_measure_ne_zero (μ := Measure.count) (ne_of_gt hApos)
    rcases hypercubePositiveSingletonReachability (N := N) (ε := ε) x y with ⟨n, hn⟩
    -- Proof comment: a positive singleton path to some chosen `y ∈ A` gives positive mass to `A`.
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact measure_mono (Set.singleton_subset_iff.mpr hyA)

-- Proof sketch: the transition matrix is symmetric, hence doubly stochastic, so averaging over
-- all hypercube vertices is preserved by one step.
/-- The uniform distribution on `{0,1}^N` is invariant for the lazy
hypercube walk. -/
theorem uniformDistribution_isInvariant :
    Kernel.Invariant (lazyKernel N ε)
      (uniformDistribution N : Measure (Vertex N)) := by
  -- Invariance is the finite balance equation at each vertex.
  rw [lazyKernel, discreteMatrixKernel_invariant_iff]
  intro y
  rw [tsum_fintype]
  have hunif :
      ∀ x : Vertex N,
        (uniformDistribution N : Measure (Vertex N)) {x} =
          (Fintype.card (Vertex N) : ℝ≥0∞)⁻¹ :=
    fun x ↦ uniformDistribution_apply_singleton (N := N) x
  simp_rw [hunif]
  rw [← Finset.mul_sum, hypercubeLazyTransitionMatrix_columnSum N ε, mul_one]

/-- The real-valued flip weights vanish on the diagonal because no
single coordinate flip fixes a hypercube state. -/
private theorem hypercubeFlipWeightReal_selfSum_eq_zero
    (x : Vertex N) :
    ∑ i : Fin N,
      (if x = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) = 0 := by
  -- Proof comment: every real-valued flip weight vanishes because a single coordinate flip never
  -- fixes a hypercube state.
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hneq : ¬ x = flipAt x i := by
    intro h
    exact flipAt_ne_self (N := N) x i h.symm
  simp [hneq]

/-- The lazy hypercube kernel acts on a real test function by keeping
mass `ε` at `x` and averaging the `N` coordinate flips with weight `(1 - ε) / N`. -/
theorem integral_lazyKernel
    (f : Vertex N → ℝ) (x : Vertex N) :
    ∫ y, f y ∂ lazyKernel N ε x =
      (ε : ℝ) * f x + ((1 - (ε : ℝ)) / N) * ∑ i : Fin N, f (flipAt x i) := by
  change ∫ y, f y ∂discreteMatrixKernel (lazyTransitionMatrix N ε) x = _
  rw [integral_discreteMatrixKernel_eq_tsum_of_summable_norm
    (lazyTransitionMatrix_isStochastic N ε) f x (Summable.of_finite), tsum_fintype]
  -- Proof comment: expand the one-step row into the holding mass and the `N` possible flips.
  calc
    ∑ y : Vertex N, (lazyTransitionMatrix N ε x y).toReal * f y
      = ∑ y : Vertex N,
          (((if y = x then (ε : ℝ) else 0) +
              ∑ i : Fin N,
                if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y) := by
          refine Finset.sum_congr rfl ?_
          intro y hy
          by_cases hyx : y = x
          · subst hyx
            have hflipZeroReal :
                ∑ i : Fin N,
                  (if y = flipAt y i then ((1 - (ε : ℝ)) / N) else 0) = 0 :=
              hypercubeFlipWeightReal_selfSum_eq_zero (N := N) (ε := ε) y
            have hε_nonneg : 0 ≤ (ε : ℝ) := le_of_lt ε.2.1
            calc
              (lazyTransitionMatrix N ε y y).toReal * f y = (ε : ℝ) * f y := by
                simp [lazyTransitionMatrix, hε_nonneg]
              _ = (((if y = y then (ε : ℝ) else 0) +
                    ∑ i : Fin N,
                      if y = flipAt y i then ((1 - (ε : ℝ)) / N) else 0) * f y) := by
                    simp [hflipZeroReal]
          · have htoReal :
                (∑ i : Fin N,
                  if y = flipAt x i then
                    ENNReal.ofReal ((1 - (ε : ℝ)) / N)
                  else 0).toReal =
                  ∑ i : Fin N,
                    if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0 := by
              have hflipWeight_nonneg : 0 ≤ ((1 - (ε : ℝ)) / N : ℝ) := by
                refine div_nonneg (sub_nonneg.mpr (le_of_lt ε.2.2)) ?_
                exact_mod_cast Nat.zero_le N
              rw [ENNReal.toReal_sum]
              · refine Finset.sum_congr rfl ?_
                intro i hi
                by_cases hyi : y = flipAt x i <;> simp [hyi, hflipWeight_nonneg]
              · intro i hi
                by_cases hyi : y = flipAt x i
                · simp [hyi]
                · simp [hyi]
            calc
              (lazyTransitionMatrix N ε x y).toReal * f y =
                  (∑ i : Fin N,
                    if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y := by
                    simp [lazyTransitionMatrix, hyx, htoReal]
              _ = (((if y = x then (ε : ℝ) else 0) +
                    ∑ i : Fin N,
                      if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y) := by
                    simp [hyx]
    _ = ∑ y : Vertex N, (if y = x then (ε : ℝ) else 0) * f y +
          ∑ y : Vertex N,
            (∑ i : Fin N,
              if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro y hy
          ring
    _ = (ε : ℝ) * f x +
          ∑ y : Vertex N,
            (∑ i : Fin N,
              if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y := by
          congr 1
          simpa using
            (Finset.sum_eq_single_of_mem x (Finset.mem_univ x)
              (by
                intro y hy hyx
                simp [hyx]))
    _ = (ε : ℝ) * f x +
          ∑ y : Vertex N,
            ∑ i : Fin N,
              (if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro y hy
          rw [Finset.sum_mul]
    _ = (ε : ℝ) * f x +
          ∑ i : Fin N,
            ∑ y : Vertex N,
              (if y = flipAt x i then ((1 - (ε : ℝ)) / N) else 0) * f y := by
          rw [Finset.sum_comm]
    _ = (ε : ℝ) * f x +
          ∑ i : Fin N, ((1 - (ε : ℝ)) / N) * f (flipAt x i) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          simpa using
            (Finset.sum_eq_single_of_mem (flipAt x i)
              (Finset.mem_univ (flipAt x i))
              (by
                intro y hy hyx
                simp [hyx]))
    _ = (ε : ℝ) * f x + ((1 - (ε : ℝ)) / N) * ∑ i : Fin N, f (flipAt x i) := by
          rw [← Finset.mul_sum]

end LazyHypercube

end ProbabilityTheory.Hypercube
