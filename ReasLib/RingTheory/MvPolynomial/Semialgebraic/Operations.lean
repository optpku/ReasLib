/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Projection
public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
public import ReasLib.Set.Indicator
public import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Operations on semialgebraic functions

Real polynomial evaluations and extended-real indicators of semialgebraic sets
are semialgebraic. Functions valued in `WithTop ℝ` are closed under finite
pointwise sums and products, and under composition with coordinatewise
semialgebraic real-valued maps.

The graph constructions impose polynomial equations on intermediate real values
and project away those coordinates. A zero factor gives a finite product of zero
even when the other factor is `⊤`. The locus with value `⊤` is semialgebraic
because it is the complement of the projection of the finite graph.
-/

public section

open scoped BigOperators

universe u v

/-- A polynomial equation in one test is semialgebraic. -/
private lemma semialgebraicEqTest {ι : Type*} [Finite ι] (p : MvPolynomial ι ℝ) :
    Set.isSemialgebraic {x | MvPolynomial.eval x p = 0} := by
  -- Index the sole equation by `Unit`.
  exact (Set.isSemialgebraic_of_equations (fun _ : Unit ↦ p)).congr
    (fun _ ↦ ⟨fun h ↦ h (), fun h _ ↦ h⟩)

/-- The finite graph of real polynomial evaluation is cut out by equating the polynomial in
the input coordinates `some i` to the output coordinate `none`. -/
theorem Function.mem_finiteGraph_coe_eval_iff {ι : Type*} (p : MvPolynomial ι ℝ)
    (point : Option ι → ℝ) :
    point ∈ Function.finiteGraph (fun entries ↦ (MvPolynomial.eval entries p : WithTop ℝ)) ↔
      MvPolynomial.eval point (MvPolynomial.rename some p - MvPolynomial.X none) = 0 := by
  simp only [Function.mem_finiteGraph, WithTop.coe_inj, map_sub, MvPolynomial.eval_rename,
    MvPolynomial.eval_X, sub_eq_zero]

/-- Evaluating a real polynomial gives a semialgebraic function. -/
theorem Function.isSemialgebraic_eval {ι : Type u} [Finite ι] (poly : MvPolynomial ι ℝ) :
    Function.isSemialgebraic (fun point ↦ (MvPolynomial.eval point poly : WithTop ℝ)) := by
  -- Rename the inputs to `some` and subtract the graph coordinate `none`.
  apply Function.isSemialgebraic_iff.mpr
  refine (semialgebraicEqTest (MvPolynomial.rename some poly - MvPolynomial.X none)).congr ?_
  intro point
  exact (Function.mem_finiteGraph_coe_eval_iff poly point).symm

/-- The extended-real indicator of a semialgebraic set is semialgebraic. -/
theorem Function.isSemialgebraic_indicatorTop {ι : Type u} [Finite ι] (region : Set (ι → ℝ))
    (hRegion : region.isSemialgebraic) :
    Function.isSemialgebraic region.indicatorTop := by
  -- The finite graph is the zero slice over the region; outside it the value is `⊤`.
  apply Function.isSemialgebraic_iff.mpr
  have hZero : Set.isSemialgebraic {x : Option ι → ℝ | x none = 0} := by
    simpa using Set.isSemialgebraic_of_equations (fun _ : Unit ↦ MvPolynomial.X (none : Option ι))
  convert Set.isSemialgebraic_binary (Set.isSemialgebraic_preimage some hRegion) hZero And using 1
  ext point
  by_cases h : point ∘ some ∈ region
  · simp [Function.mem_finiteGraph, Set.indicatorTop, h, eq_comm]
  · simp [Function.mem_finiteGraph, Set.indicatorTop, h]

/-- A finite-value test is semialgebraic when its inputs and output
are selected coordinates. -/
lemma Function.isSemialgebraic_value_eq_coord {ι κ : Type*} [Finite ι] [Finite κ]
    {f : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f) (r : ι → κ) (k : κ) :
    Set.isSemialgebraic {x : κ → ℝ | f (x ∘ r) = (x k : WithTop ℝ)} := by
  -- Pull back the finite graph, using `k` for its output coordinate.
  exact Set.isSemialgebraic_preimage (Option.elim' k r) (Function.isSemialgebraic_iff.mp hf)

/-- The zero locus of a semialgebraic function is semialgebraic. -/
private lemma semialgebraicZeroValue {ι : Type*} [Finite ι] {f : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) : Set.isSemialgebraic {x | f x = 0} := by
  -- Project the graph restricted to output zero.
  have hGraph := Function.isSemialgebraic_value_eq_coord hf (Sum.inl : ι → Sum ι Unit) (Sum.inr ())
  have hZero := semialgebraicEqTest (MvPolynomial.X (Sum.inr () : Sum ι Unit))
  refine (Set.isSemialgebraic_exists_block (Set.isSemialgebraic_binary hGraph hZero And)).congr ?_
  intro x
  constructor
  · rintro ⟨y, hValue, hTest⟩
    have hy : y () = 0 := by simpa only [MvPolynomial.eval_X, Sum.elim_inr] using hTest
    simpa only [Set.mem_ofPred_eq, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hy,
      WithTop.coe_zero] using hValue
  · intro hx
    refine ⟨fun _ ↦ 0, hx, ?_⟩
    rw [MvPolynomial.eval_X]
    rfl

/-- A semialgebraic function's top locus is semialgebraic. -/
lemma Function.isSemialgebraic_top_locus {ι : Type*} [Finite ι] {f : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) : Set.isSemialgebraic {x | f x = ⊤} := by
  -- Having value `⊤` is the complement of admitting a finite graph value.
  have h := Set.isSemialgebraic_exists_block
    (Function.isSemialgebraic_value_eq_coord hf (Sum.inl : ι → Sum ι Unit) (Sum.inr ()))
  refine (Set.isSemialgebraic_compl h).congr ?_
  intro x
  change (¬ ∃ y : Unit → ℝ, f x = (y () : WithTop ℝ)) ↔ f x = ⊤
  cases f x using WithTop.recTopCoe with
  | top => simp
  | coe a => simp only [WithTop.coe_eq_coe, WithTop.coe_ne_top, iff_false, not_not]
             exact ⟨fun _ ↦ a, rfl⟩

/-- If a real polynomial relation describes an operation on two
finite graph values, its graph can be projected to the input and the result. -/
private lemma semialgebraicBinaryValue {ι : Type*} [Finite ι]
    {f g : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f) (hg : Function.isSemialgebraic g)
    (p : MvPolynomial (Sum (Option ι) Bool) ℝ) :
    Set.isSemialgebraic {x : Option ι → ℝ | ∃ a b : ℝ,
      f (x ∘ some) = a ∧ g (x ∘ some) = b ∧
        MvPolynomial.eval (Sum.elim x (fun k ↦ Bool.rec a b k)) p = 0} := by
  -- Introduce two real coordinates for the operands, then eliminate them together.
  have hh := Set.isSemialgebraic_binary (Function.isSemialgebraic_value_eq_coord hg (Sum.inl ∘ some) (Sum.inr true))
    (semialgebraicEqTest p) And
  have h := Set.isSemialgebraic_exists_block
    (Set.isSemialgebraic_binary (Function.isSemialgebraic_value_eq_coord hf (Sum.inl ∘ some) (Sum.inr false)) hh And)
  refine h.congr ?_
  intro x
  constructor
  · rintro ⟨y, ha, hb, hr⟩
    have he : (fun k ↦ Bool.rec (y false) (y true) k) = y := by
      funext k
      cases k <;> rfl
    exact ⟨y false, y true, ha, hb, he.symm ▸ hr⟩
  · rintro ⟨a, b, ha, hb, hr⟩
    let y : Bool → ℝ := fun k ↦ Bool.rec a b k
    exact ⟨y, ha, hb, hr⟩

/-- The sum of two semialgebraic functions is semialgebraic. -/
lemma Function.isSemialgebraic_add {ι : Type*} [Finite ι] {f g : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) (hg : Function.isSemialgebraic g) :
    Function.isSemialgebraic (fun x ↦ f x + g x) := by
  -- A finite sum value is present exactly when both summands are finite.
  apply Function.isSemialgebraic_iff.mpr
  let p : MvPolynomial (Sum (Option ι) Bool) ℝ :=
    MvPolynomial.X (Sum.inr false) + MvPolynomial.X (Sum.inr true) - MvPolynomial.X (Sum.inl none)
  refine (semialgebraicBinaryValue hf hg p).congr ?_
  intro x
  simp only [Function.mem_finiteGraph, Set.mem_ofPred_eq, p, MvPolynomial.eval_sub, map_add,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
  generalize f (x ∘ some) = a
  generalize g (x ∘ some) = b
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe <;> simp [← WithTop.coe_add]

/-- A finite product either multiplies two finite values or results
from a zero factor. -/
private lemma withTopMul_eq_coe_iff (a b : WithTop ℝ) (c : ℝ) :
    a * b = (c : WithTop ℝ) ↔
      (∃ d e : ℝ, a = d ∧ b = e ∧ d * e = c) ∨ ((a = 0 ∨ b = 0) ∧ c = 0) := by
  -- Separate the top cases, including zero times top, before comparing real values.
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe
  · simp
  · simp [WithTop.top_mul', eq_comm (a := c)]
    split_ifs <;> simp_all [eq_comm (a := c)]
  · simp [WithTop.mul_top', eq_comm (a := c)]
    split_ifs <;> simp_all [eq_comm (a := c)]
  · simp only [← WithTop.coe_mul, WithTop.coe_inj, exists_and_left, ↓existsAndEq,
      true_and, exists_eq_left', WithTop.coe_eq_zero]
    refine ⟨Or.inl, ?_⟩
    rintro (h | ⟨(h | h), hc⟩)
    · exact h
    · simp [h, hc]
    · simp [h, hc]

/-- The product of two semialgebraic functions is semialgebraic. -/
lemma Function.isSemialgebraic_mul {ι : Type*} [Finite ι] {f g : (ι → ℝ) → WithTop ℝ}
    (hf : Function.isSemialgebraic f) (hg : Function.isSemialgebraic g) :
    Function.isSemialgebraic (fun x ↦ f x * g x) := by
  -- Combine the finite-factor relation with the zero-output slice of either zero locus.
  apply Function.isSemialgebraic_iff.mpr
  let p : MvPolynomial (Sum (Option ι) Bool) ℝ :=
    MvPolynomial.X (Sum.inr false) * MvPolynomial.X (Sum.inr true) - MvPolynomial.X (Sum.inl none)
  have hZeroFactor := Set.isSemialgebraic_binary
    (Set.isSemialgebraic_preimage some (semialgebraicZeroValue hf))
    (Set.isSemialgebraic_preimage some (semialgebraicZeroValue hg)) Or
  have hZero := Set.isSemialgebraic_binary hZeroFactor
    (semialgebraicEqTest (MvPolynomial.X (none : Option ι))) And
  refine (Set.isSemialgebraic_binary (semialgebraicBinaryValue hf hg p) hZero Or).congr ?_
  intro x
  simpa only [Function.mem_finiteGraph, Set.mem_ofPred_eq, p, MvPolynomial.eval_sub, map_mul,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero]
    using (withTopMul_eq_coe_iff (f (x ∘ some)) (g (x ∘ some)) (x none)).symm

/-- A finite pointwise sum of semialgebraic functions is semialgebraic. -/
theorem Function.isSemialgebraic_finsetSum {ι : Type u} {κ : Type v} [Finite ι]
    (indices : Finset κ) (family : κ → (ι → ℝ) → WithTop ℝ)
    (hFamily : ∀ idx ∈ indices, Function.isSemialgebraic (family idx)) :
    Function.isSemialgebraic (fun point ↦ ∑ idx ∈ indices, family idx point) := by
  classical
  -- Start with the constant zero polynomial and add one summand at a time.
  induction indices using Finset.induction_on with
  | empty => simpa using Function.isSemialgebraic_eval (0 : MvPolynomial ι ℝ)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      Function.isSemialgebraic_add (hFamily i (Finset.mem_insert_self _ _))
        (ih fun j hj ↦ hFamily j (Finset.mem_insert_of_mem hj))

/-- A finite pointwise product of semialgebraic functions is semialgebraic,
using `WithTop` multiplication: zero times `⊤` is zero, and a nonzero factor times `⊤` is `⊤`. -/
theorem Function.isSemialgebraic_finsetProd {ι : Type u} {κ : Type v} [Finite ι]
    (indices : Finset κ) (family : κ → (ι → ℝ) → WithTop ℝ)
    (hFamily : ∀ idx ∈ indices, Function.isSemialgebraic (family idx)) :
    Function.isSemialgebraic (fun point ↦ ∏ idx ∈ indices, family idx point) := by
  classical
  -- Start with the constant one polynomial and multiply by each new factor.
  induction indices using Finset.induction_on with
  | empty => simpa using Function.isSemialgebraic_eval (1 : MvPolynomial ι ℝ)
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      Function.isSemialgebraic_mul (hFamily i (Finset.mem_insert_self _ _))
        (ih fun j hj ↦ hFamily j (Finset.mem_insert_of_mem hj))

/-- Composition with a coordinatewise semialgebraic real-valued map preserves
semialgebraicity. -/
theorem Function.isSemialgebraic_comp {ι : Type u} {κ : Type v} [Finite ι] [Finite κ]
    (inner : (ι → ℝ) → κ → ℝ) (outer : (κ → ℝ) → WithTop ℝ)
    (hInner : ∀ idx, Function.isSemialgebraic (fun point ↦ (inner point idx : WithTop ℝ)))
    (hOuter : Function.isSemialgebraic outer) :
    Function.isSemialgebraic (outer ∘ inner) := by
  -- Join the inner coordinate graphs and the outer graph on their intermediate tuple.
  apply Function.isSemialgebraic_iff.mpr
  have hCoords := Set.isSemialgebraic_of_finite_predicates
    (fun j (x : Sum (Option ι) κ → ℝ) ↦ (inner (x ∘ Sum.inl ∘ some) j : WithTop ℝ) = x (.inr j))
    (fun j ↦ Function.isSemialgebraic_value_eq_coord (hInner j) (Sum.inl ∘ some) (.inr j)) (fun P ↦ ∀ j, P j)
  have hOuter' := Function.isSemialgebraic_value_eq_coord hOuter Sum.inr (Sum.inl (none : Option ι))
  refine (Set.isSemialgebraic_exists_block (Set.isSemialgebraic_binary hCoords hOuter' And)).congr ?_
  intro x
  rw [Function.mem_finiteGraph]
  constructor
  · rintro ⟨y, hy, hy'⟩
    have he : inner (x ∘ some) = y := funext (fun j ↦ WithTop.coe_eq_coe.mp (hy j))
    change outer y = (x none : WithTop ℝ) at hy'
    simpa only [Function.comp_apply, he] using hy'
  · intro hx
    exact ⟨inner (x ∘ some), fun _ ↦ rfl, hx⟩

/-- A finite graph pulls back along any restriction
of the input coordinates, keeping its real value coordinate. -/
lemma Function.isSemialgebraic_comp_coordinates {ι κ : Type*} [Finite ι] [Finite κ]
    {f : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f) (j : ι → κ) :
    Function.isSemialgebraic (fun z ↦ f (z ∘ j)) := by
  -- Relabel each input coordinate and preserve the finite value at none.
  exact Set.isSemialgebraic_preimage (Option.map j) (Function.isSemialgebraic_iff.mp hf)

/-- The real graph of a sum of three semialgebraic
functions is the two-coordinate projection of a semialgebraic witness set. -/
private lemma Function.isSemialgebraic_add3GraphWitness {ι : Type*} [Finite ι]
    {f g h : (ι → ℝ) → WithTop ℝ} (hf : Function.isSemialgebraic f)
    (hg : Function.isSemialgebraic g) (hh : Function.isSemialgebraic h) :
    ∃ S : Set (Option (Option (Option ι)) → ℝ), S.isSemialgebraic ∧
      (fun z : Option (Option ι) → ℝ ↦ z ∘ some) ''
        ((fun z : Option (Option (Option ι)) → ℝ ↦ z ∘ some) '' S) =
      Function.finiteGraph (fun x ↦ f x + g x + h x) := by
  -- Record the first two values separately. The last value is the total minus those two.
  let embed : Option ι → Option (Option (Option ι)) := fun i ↦ some (some i)
  let p (value : MvPolynomial (Option (Option (Option ι))) ℝ) :
      Option ι → MvPolynomial (Option (Option (Option ι))) ℝ :=
    fun i ↦ i.elim value (fun j ↦ MvPolynomial.X (embed (some j)))
  let A : MvPolynomial (Option (Option (Option ι))) ℝ := MvPolynomial.X none
  let B : MvPolynomial (Option (Option (Option ι))) ℝ := MvPolynomial.X (some none)
  let C := MvPolynomial.X (embed none) - A - B
  let pull (q : Option ι → MvPolynomial (Option (Option (Option ι))) ℝ)
      (S : Set (Option ι → ℝ)) := (fun z i ↦ MvPolynomial.eval z (q i)) ⁻¹' S
  let S := (pull (p A) (Function.finiteGraph f) ∩ pull (p B) (Function.finiteGraph g)) ∩
    pull (p C) (Function.finiteGraph h)
  refine ⟨S, Set.isSemialgebraic_binary
    (Set.isSemialgebraic_binary (Set.isSemialgebraic_preimage_polynomial hf (p A))
      (Set.isSemialgebraic_preimage_polynomial hg (p B)) And)
    (Set.isSemialgebraic_preimage_polynomial hh (p C)) And, ?_⟩
  have memWitness (z : Option (Option (Option ι)) → ℝ) : z ∈ S ↔
      (f (((z ∘ some) ∘ some) ∘ some) = (z none : WithTop ℝ) ∧
        g (((z ∘ some) ∘ some) ∘ some) = (z (some none) : WithTop ℝ)) ∧
      h (((z ∘ some) ∘ some) ∘ some) =
        ((z (some (some none)) - z none - z (some none) : ℝ) : WithTop ℝ) := by
    simp only [S, pull, Set.mem_inter_iff, Set.mem_preimage, Function.finiteGraph,
      Set.mem_ofPred_eq, p, Function.comp_def, Option.elim_some, Option.elim_none, A, B, C,
      MvPolynomial.eval_X, map_sub, embed]
  ext z
  simp only [Set.mem_image, Function.finiteGraph, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    -- A witness evaluates the sum at three finite real values.
    obtain ⟨⟨hf', hg'⟩, hh'⟩ := (memWitness w).mp hw
    rw [hf', hg', hh', ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
    dsimp only [Function.comp_apply]
    linarith
  · intro hz
    -- A finite sum forces the first two values to be finite, so they supply witnesses.
    have hfinite : f (z ∘ some) + g (z ∘ some) + h (z ∘ some) < ⊤ :=
      hz.trans_lt (WithTop.coe_lt_top _)
    have hblocks := WithTop.add_lt_top.mp (WithTop.add_lt_top.mp hfinite).1
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hblocks.1.ne_top
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hblocks.2.ne_top
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp (WithTop.add_lt_top.mp hfinite).2.ne_top
    have hsum : a + b + c = z none := by
      simpa only [← ha, ← hb, ← hc, ← WithTop.coe_add, WithTop.coe_eq_coe] using hz
    have hc' : c = z none - a - b := by linarith
    refine ⟨fun j ↦ j.elim b z, ⟨fun i ↦ i.elim a (fun j ↦ j.elim b z), ?_, rfl⟩, rfl⟩
    exact (memWitness _).mpr ⟨⟨ha.symm, hb.symm⟩,
      hc.symm.trans (congrArg (fun t : ℝ ↦ (t : WithTop ℝ)) hc')⟩
