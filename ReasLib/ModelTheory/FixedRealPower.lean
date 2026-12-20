/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Function
public import Mathlib.ModelTheory.Algebra.Ring.Definability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Definability with fixed real powers

This module expands the ring language on the reals by a unary symbol for each
real exponent. Each symbol acts by the corresponding power on positive inputs
and takes the value zero on nonpositive inputs.

Real semialgebraic sets are definable with real parameters already in the ring
language. In the expanded language, the closure lemmas give definability of
arithmetic operations, comparisons, and finite sums of definable functions,
including Euclidean norms and inner products of definable coordinate maps.
-/

public section

open scoped BigOperators Topology

open FirstOrder in
/-- A single polynomial equation is definable with real
parameters in the language of rings. -/
private lemma definablePolynomialZero [Ring.CompatibleRing ℝ]
    {ι : Type*} (P : MvPolynomial ι ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring {x | MvPolynomial.eval x P = 0} := by
  -- The zero locus of the principal ideal is the zero set of its generator.
  have hZero := (Ring.mvPolynomial_zeroLocus_definable {P}).mono (Set.subset_univ _)
  rw [MvPolynomial.zeroLocus_span] at hZero
  simpa only [Finset.coe_singleton, Set.mem_singleton_iff, forall_eq, MvPolynomial.aeval_eq_eval]
    using hZero

open FirstOrder in
/-- Strict polynomial negativity is definable with real
parameters in the language of rings. -/
private lemma definablePolynomialNegative [Ring.CompatibleRing ℝ]
    {ι : Type*} (P : MvPolynomial ι ℝ) :
    (Set.univ : Set ℝ).Definable Language.ring {x | MvPolynomial.eval x P < 0} := by
  -- Over ℝ, `b < 0` is equivalent to `b * z ^ 2 + 1 = 0` for some `z`.
  let Q : MvPolynomial (ι ⊕ Unit) ℝ :=
    MvPolynomial.rename Sum.inl P * MvPolynomial.X (Sum.inr ()) ^ 2 + 1
  have hSet : {x | MvPolynomial.eval x P < 0} =
      {x : ι → ℝ | ∃ z : Unit → ℝ, Sum.elim x z ∈ {y | MvPolynomial.eval y Q = 0}} := by
    ext x
    have hEval (z : Unit → ℝ) : MvPolynomial.eval (Sum.elim x z) Q =
        MvPolynomial.eval x P * (z ()) ^ 2 + 1 := by
      simp only [Q, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_rename,
        MvPolynomial.eval_X, Sum.elim_inr, Sum.elim_comp_inl]
    simp only [Set.mem_ofPred_eq, hEval]
    constructor
    · intro hx
      have hNonneg := neg_nonneg.mpr (inv_nonpos.mpr hx.le)
      refine ⟨fun _ ↦ Real.sqrt (-(MvPolynomial.eval x P)⁻¹), ?_⟩
      rw [Real.sq_sqrt hNonneg, mul_neg, mul_inv_cancel₀ hx.ne, neg_add_cancel]
    · rintro ⟨z, hz⟩
      by_contra! hx
      linarith [mul_nonneg hx (sq_nonneg (z ()))]
  rw [hSet]
  exact (definablePolynomialZero Q).exists_of_finite

open FirstOrder in
/-- A real semialgebraic set is definable in the language
of rings with real parameters. -/
lemma Set.isSemialgebraic_definable [Ring.CompatibleRing ℝ]
    {ι : Type*} [Finite ι] {S : Set (ι → ℝ)} (hS : S.isSemialgebraic) :
    (Set.univ : Set ℝ).Definable Language.ring S := by
  -- Read each piece as a finite intersection, then take their finite union.
  obtain ⟨pieces, tests, eqPoly, ltPoly, hPresentation⟩ := Set.isSemialgebraic_iff.mp hS
  have hPiece (p : Fin pieces) : (Set.univ : Set ℝ).Definable Language.ring
      {x | ∀ j, MvPolynomial.eval x (eqPoly p j) = 0 ∧ MvPolynomial.eval x (ltPoly p j) < 0} := by
    rw [← iInter_ofPred]
    exact Set.definable_iInter_of_finite fun j ↦
      (definablePolynomialZero (eqPoly p j)).inter (definablePolynomialNegative (ltPoly p j))
  have hSet : S = {x | ∃ p, ∀ j, MvPolynomial.eval x (eqPoly p j) = 0 ∧
      MvPolynomial.eval x (ltPoly p j) < 0} := Set.ext hPresentation
  rw [hSet, ← iUnion_ofPred]
  exact Set.definable_iUnion_of_finite hPiece

namespace FixedRealPower

open FirstOrder

/-- Each real exponent gives a separate unary function symbol. -/
inductive PowerSymbol : ℕ → Type
  | power (exponent : ℝ) : PowerSymbol 1

/-- The language of the fixed real power functions alone. -/
@[expose] def powerLanguage : Language where
  Functions := PowerSymbol
  Relations := fun _ ↦ Empty

/-- Interpret each fixed power on positive inputs and extend by zero. -/
@[expose] noncomputable instance powerStructure : powerLanguage.Structure ℝ where
  funMap {_} symbol := match symbol with
    | .power exponent => fun point ↦ if 0 < point 0 then point 0 ^ exponent else 0
  RelMap symbol := Empty.elim symbol

/-- The unary power symbol evaluates to the real power at positive inputs
and to zero at nonpositive inputs. -/
lemma funMap_power (exponent : ℝ) (x : Fin 1 → ℝ) :
    Language.Structure.funMap (L := powerLanguage) (.power exponent) x =
      if 0 < x 0 then x 0 ^ exponent else 0 := rfl

/-- The real ring language expanded by all fixed unary powers. -/
abbrev language : Language := Language.ring.sum powerLanguage

/-- The expanded language contains the ordinary ring symbols. -/
abbrev ringInclusion : Language.ring →ᴸ language := Language.LHom.sumInl

/-- The expanded language on the reals uses the ordinary ring operations and
the zero-extended unary real powers. -/
@[expose] noncomputable instance languageStructure : language.Structure ℝ :=
  @Language.sumStructure Language.ring powerLanguage ℝ
    (Ring.compatibleRingOfRing ℝ).toStructure powerStructure

private lemma ringDefinableToExpansion {ι : Type*} {S : Set (ι → ℝ)}
    (h : @Set.Definable ℝ Set.univ Language.ring
      (Ring.compatibleRingOfRing ℝ).toStructure ι S) :
    (Set.univ : Set ℝ).Definable language S :=
  @Set.Definable.map_expansion ℝ Set.univ Language.ring
    (Ring.compatibleRingOfRing ℝ).toStructure ι S language languageStructure h
    ringInclusion (@Language.LHom.sumInl_isExpansionOn Language.ring powerLanguage ℝ
      (Ring.compatibleRingOfRing ℝ).toStructure powerStructure)

/-- In bounded coordinates the graph of a fixed power has a
nonpositive-input branch and two positive-input equations using nonnegative exponents. -/
private lemma compactifiedPowerGraphCases {u v : ℝ} (a : ℝ) (hu : |u| < 1) (hv : |v| < 1) :
    (v / (1 - |v|) = if 0 < u / (1 - |u|) then (u / (1 - |u|)) ^ a else 0) ↔
      (u ≤ 0 ∧ v = 0) ∨ (0 < u ∧ 0 < v ∧
        if 0 ≤ a then v * (1 - u) ^ a = (1 - v) * u ^ a
        else v * u ^ (-a) = (1 - v) * (1 - u) ^ (-a)) := by
  have huDen := sub_pos.mpr hu
  have hvDen := sub_pos.mpr hv
  have hInput : 0 < u / (1 - |u|) ↔ 0 < u := div_pos_iff_of_pos_right huDen
  have hOutput : 0 < v / (1 - |v|) ↔ 0 < v := div_pos_iff_of_pos_right hvDen
  by_cases huPos : 0 < u
  · -- On the positive branch the output also has to be positive.
    have hPow := Real.rpow_pos_of_pos (hInput.mpr huPos) a
    rw [ite_eq_left (hInput.mpr huPos)]
    simp only [huPos, true_and, huPos.not_ge, false_and, false_or]
    have hCore (hvPos : 0 < v) :
        v / (1 - |v|) = (u / (1 - |u|)) ^ a ↔
          if 0 ≤ a then v * (1 - u) ^ a = (1 - v) * u ^ a
          else v * u ^ (-a) = (1 - v) * (1 - u) ^ (-a) := by
      -- Clear only positive denominators, reversing the power fraction for a < 0.
      have huSmall : 0 < 1 - u := by rwa [abs_of_pos huPos] at huDen
      have hvSmall : 0 < 1 - v := by rwa [abs_of_pos hvPos] at hvDen
      rw [abs_of_pos huPos, abs_of_pos hvPos]
      by_cases ha : 0 ≤ a
      · rw [ite_eq_left ha, Real.div_rpow huPos.le huSmall.le,
          div_eq_div_iff hvSmall.ne' (Real.rpow_pos_of_pos huSmall a).ne', mul_comm (1 - v)]
      · have hneg : (u / (1 - u)) ^ a = ((u / (1 - u)) ^ (-a))⁻¹ := by
          rw [← Real.rpow_neg (div_nonneg huPos.le huSmall.le), neg_neg]
        rw [ite_eq_right ha, hneg, Real.div_rpow huPos.le huSmall.le, inv_div,
          div_eq_div_iff hvSmall.ne' (Real.rpow_pos_of_pos huPos (-a)).ne', mul_comm (1 - v)]
    exact ⟨fun h ↦ ⟨hOutput.mp (h ▸ hPow), (hCore (hOutput.mp (h ▸ hPow))).mp h⟩,
      fun ⟨hvPos, h⟩ ↦ (hCore hvPos).mpr h⟩
  · -- With a nonpositive input the zero extension has exactly the zero output.
    simp only [ite_eq_right (huPos ∘ hInput.mp), huPos, false_and, or_false,
      le_of_not_gt huPos, true_and, div_eq_zero_iff, hvDen.ne', or_false]

/-- Semialgebraic sets remain definable in the fixed-power expansion. -/
private lemma definableOfSemialgebraic {ι : Type*} [Finite ι] {S : Set (ι → ℝ)}
    (hS : S.isSemialgebraic) : (Set.univ : Set ℝ).Definable language S := by
  -- The ring formulas retain their interpretation under the language inclusion.
  exact ringDefinableToExpansion (@Set.isSemialgebraic_definable (Ring.compatibleRingOfRing ℝ) _ _ S hS)

/-- Polynomial evaluation is definable in the fixed-power expansion. -/
private lemma definablePolynomial {ι : Type*} (polynomial : MvPolynomial ι ℝ) :
    (Set.univ : Set ℝ).DefinableFun language (fun point ↦ MvPolynomial.eval point polynomial) := by
  -- The graph is the zero locus of the polynomial minus the output coordinate.
  have hZero := ringDefinableToExpansion
    (@definablePolynomialZero (Ring.compatibleRingOfRing ℝ) _
      (MvPolynomial.rename some polynomial - MvPolynomial.X none))
  simpa only [Set.DefinableFun, Function.tupleGraph, map_sub, MvPolynomial.eval_rename,
    MvPolynomial.eval_X, sub_eq_zero] using hZero

/-- A strict comparison of two definable real functions is definable. -/
lemma definableLt {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).Definable language {point | f point < g point} := by
  -- Pull back the strict polynomial inequality in two coordinates.
  have hNeg := ringDefinableToExpansion
    (@definablePolynomialNegative (Ring.compatibleRingOfRing ℝ) _
      (MvPolynomial.X false - MvPolynomial.X true))
  have hPair : (Set.univ : Set ℝ).DefinableMap language
      (fun point (i : Bool) ↦ if i then g point else f point) := by
    intro i
    cases i
    · exact hf
    · exact hg
  have hPreimage := hNeg.preimage_map hPair
  convert hPreimage using 1
  ext w
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
  exact sub_lt_zero.symm

/-- A weak comparison of two definable real functions is definable. -/
lemma definableLe {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).Definable language {point | f point ≤ g point} := by
  -- In the real order, a weak comparison is the complement of the reverse strict one.
  simpa only [Set.compl_ofPred, not_lt] using (definableLt hg hf).compl

/-- Every real constant is definable with real parameters. -/
lemma definableConst {ι : Type*} (value : ℝ) :
    (Set.univ : Set ℝ).DefinableFun language (fun _ : ι → ℝ ↦ value) := by
  -- The parameter set contains the prescribed constant.
  exact language.definableFun_const ι (Set.mem_univ value)

/-- Fixed positive powers preserve definability on nonnegative inputs. -/
private lemma definablePower {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f) (hnonneg : ∀ x, 0 ≤ f x)
    {exponent : ℝ} (hpos : 0 < exponent) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ f x ^ exponent) := by
  -- Compose with the unary symbol; at a zero base its extension agrees with `Real.rpow`.
  let hSymbol : language.Functions 1 := Sum.inr (.power exponent)
  have hPower := (Set.DefinableFun.fun_symbol hSymbol).of_empty (A := (Set.univ : Set ℝ))
  have hComp := hPower.comp (g := fun x (_ : Fin 1) ↦ f x) (fun _ ↦ hf)
  have hEq : (fun x ↦ Language.Structure.funMap hSymbol (fun _ ↦ f x)) =
      (fun x ↦ f x ^ exponent) := by
    funext x
    change (if 0 < f x then f x ^ exponent else 0) = f x ^ exponent
    rcases (hnonneg x).eq_or_lt with hz | hp
    · rw [← hz, ite_eq_right (lt_irrefl 0), Real.zero_rpow hpos.ne']
    · rw [ite_eq_left hp]
  rwa [hEq] at hComp

/-- Absolute value preserves definability with real parameters. -/
lemma definableAbs {ι : Type*} {f : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ |f x|) := by
  -- Split at zero and use the polynomial for negation on the negative side.
  have hNeg : (Set.univ : Set ℝ).DefinableFun language (fun x ↦ -f x) := by
    simpa only [map_neg, MvPolynomial.eval_X] using
      (definablePolynomial (-MvPolynomial.X ())).comp (g := fun x (_ : Unit) ↦ f x) (fun _ ↦ hf)
  have hAbs := Set.DefinableFun.ite (definableLt hf (definableConst 0)) hNeg hf
  have hEq : (fun x ↦ if f x < 0 then -f x else f x) = (fun x ↦ |f x|) := by
    funext x
    by_cases hx : f x < 0
    · rw [ite_eq_left hx, abs_of_neg hx]
    · rw [ite_eq_right hx, abs_of_nonneg (le_of_not_gt hx)]
  rwa [hEq] at hAbs

/-- Finite sums of definable coordinate functions are definable. -/
lemma definableSum {ι κ : Type*} [Fintype κ] {f : (ι → ℝ) → κ → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableMap language f) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ ∑ i, f x i) := by
  -- Evaluate the sum polynomial on the given coordinate map.
  simpa only [map_sum, MvPolynomial.eval_X] using
    (definablePolynomial (∑ i : κ, MvPolynomial.X i)).comp hf

/-- The positive-exponent ℓᵖ gauge is definable in fixed-power coordinates. -/
private lemma definableGauge {ι κ : Type*} [Fintype κ] (coordinate : κ → ι)
    {p : ℝ} (hp : 0 < p) : (Set.univ : Set ℝ).DefinableFun language
      (fun x ↦ (∑ i, |x (coordinate i)| ^ p) ^ (1 / p)) := by
  -- Compose the absolute coordinate powers, the sum, and the final positive power.
  refine definablePower (definableSum fun i ↦
    definablePower (definableAbs (Set.DefinableFun.proj language))
      (fun x ↦ abs_nonneg (x (coordinate i))) hp)
    (fun x ↦ Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x (coordinate i))) p)
    (one_div_pos.mpr hp)

/-- A bivariate polynomial of two definable functions is definable. -/
private lemma definableBinaryPolynomial {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) (P : MvPolynomial Bool ℝ) :
    (Set.univ : Set ℝ).DefinableFun language
      (fun x ↦ MvPolynomial.eval (fun i ↦ if i then g x else f x) P) := by
  -- The two inputs form a definable map into the polynomial's coordinate space.
  apply (definablePolynomial P).comp
  intro i
  cases i
  · exact hf
  · exact hg

/-- Sums of two definable real functions are definable. -/
lemma definableAdd {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ f x + g x) := by
  -- Use the two-variable sum polynomial.
  convert definableBinaryPolynomial hf hg (MvPolynomial.X false + MvPolynomial.X true) using 1
  funext x
  rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rfl

/-- Products of two definable real functions are definable. -/
lemma definableMul {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ f x * g x) := by
  -- Use the two-variable product polynomial.
  convert definableBinaryPolynomial hf hg (MvPolynomial.X false * MvPolynomial.X true) using 1
  funext x
  rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rfl

/-- Differences of two definable real functions are definable. -/
lemma definableSub {ι : Type*} {f g : (ι → ℝ) → ℝ}
    (hf : (Set.univ : Set ℝ).DefinableFun language f)
    (hg : (Set.univ : Set ℝ).DefinableFun language g) :
    (Set.univ : Set ℝ).DefinableFun language (fun x ↦ f x - g x) := by
  -- Use the two-variable difference polynomial.
  convert definableBinaryPolynomial hf hg (MvPolynomial.X false - MvPolynomial.X true) using 1
  funext x
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X]
  rfl

/-- Definable inputs and outputs can be substituted into a finite graph. -/
lemma definableFiniteValue {ι κ : Type*} [Finite κ] {F : (κ → ℝ) → WithTop ℝ}
    (hF : (Set.univ : Set ℝ).Definable language (Function.finiteGraph F))
    {x : (ι → ℝ) → κ → ℝ} (hx : (Set.univ : Set ℝ).DefinableMap language x)
    {r : (ι → ℝ) → ℝ} (hr : (Set.univ : Set ℝ).DefinableFun language r) :
    (Set.univ : Set ℝ).Definable language {w | F (x w) = (r w : WithTop ℝ)} := by
  -- Pull back the graph along the map formed by the input and output coordinates.
  have hMap : (Set.univ : Set ℝ).DefinableMap language
      (fun w i ↦ Option.casesOn i (r w) (x w)) := by
    intro i
    cases i with
    | none => exact hr
    | some j => exact hx j
  have hSet : (fun w i ↦ Option.casesOn i (r w) (x w)) ⁻¹' Function.finiteGraph F =
      {w | F (x w) = (r w : WithTop ℝ)} := by
    ext w
    exact Function.mem_finiteGraph
  rw [← hSet]
  exact hF.preimage_map hMap

/-- Definable domain restrictions preserve definability of a finite graph. -/
private lemma definableRestrictedGraph {ι : Type*} {F G : (ι → ℝ) → WithTop ℝ} {S : Set (ι → ℝ)}
    (hS : (Set.univ : Set ℝ).Definable language S)
    (hF : (Set.univ : Set ℝ).Definable language (Function.finiteGraph F))
    (hG : ∀ x (r : ℝ), G x = (r : WithTop ℝ) ↔ x ∈ S ∧ F x = (r : WithTop ℝ)) :
    (Set.univ : Set ℝ).Definable language (Function.finiteGraph G) := by
  -- Domain restriction amounts to intersecting the graph with a cylinder.
  have hSet : Function.finiteGraph G = (fun w ↦ w ∘ some) ⁻¹' S ∩ Function.finiteGraph F := by
    ext w
    exact (Function.mem_finiteGraph.trans (hG _ _)).trans
      (and_congr_right fun _ ↦ Function.mem_finiteGraph.symm)
  rw [hSet]
  exact (hS.preimage_comp some).inter hF

/-- Adding two finite graph values and a definable real term gives a
definable graph wherever the two finite values exist. -/
private lemma definableShiftedSumGraph {ι : Type*} [Finite ι]
    {F G K : (ι → ℝ) → WithTop ℝ} {shift : (ι → ℝ) → ℝ}
    (hF : (Set.univ : Set ℝ).Definable language (Function.finiteGraph F))
    (hG : (Set.univ : Set ℝ).Definable language (Function.finiteGraph G))
    (hShift : (Set.univ : Set ℝ).DefinableFun language shift)
    (hK : ∀ x (r : ℝ), K x = (r : WithTop ℝ) ↔
      ∃ a b : ℝ, F x = ↑a ∧ G x = ↑b ∧ r = a + shift x + b) :
    (Set.univ : Set ℝ).Definable language (Function.finiteGraph K) := by
  -- Use two extra real coordinates for the witnesses, then project them out.
  let left : Bool := false
  let right : Bool := true
  let x (w : Option ι ⊕ Bool → ℝ) (i : ι) := w (Sum.inl (some i))
  have hx : (Set.univ : Set ℝ).DefinableMap language x :=
    fun _ ↦ Set.DefinableFun.proj language
  have hL := definableFiniteValue hF hx (Set.DefinableFun.proj language (i := Sum.inr left))
  have hR := definableFiniteValue hG hx (Set.DefinableFun.proj language (i := Sum.inr right))
  have hEq := (Set.DefinableFun.proj language (i := Sum.inl (none : Option ι))).ofPred_eq
    (definableAdd (definableAdd (Set.DefinableFun.proj language (i := Sum.inr left))
      (hShift.comp hx)) (Set.DefinableFun.proj language (i := Sum.inr right)))
  have hProject := (hL.inter (hR.inter hEq)).exists_of_finite
  convert hProject using 1
  ext w
  rw [Function.mem_finiteGraph, hK]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, x, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨a, b, hA, hB, hSum⟩
    exact ⟨fun i ↦ if i then b else a, hA, hB, hSum⟩
  · rintro ⟨u, hA, hB, hSum⟩
    exact ⟨u left, u right, hA, hB, hSum⟩

/-- Pulling back finite graph inputs by coordinate projection preserves
definability. -/
private lemma definableFiniteGraph_comp {ι κ : Type*} {F : (κ → ℝ) → WithTop ℝ}
    (hF : (Set.univ : Set ℝ).Definable language (Function.finiteGraph F)) (coordinate : κ → ι) :
    (Set.univ : Set ℝ).Definable language (Function.finiteGraph (fun x ↦ F (x ∘ coordinate))) := by
  -- Relabel the inputs while keeping the output coordinate fixed.
  have hSet : (fun w ↦ w ∘ Option.map coordinate) ⁻¹' Function.finiteGraph F =
      Function.finiteGraph (fun x ↦ F (x ∘ coordinate)) := by
    ext w
    exact Function.mem_finiteGraph.trans Function.mem_finiteGraph.symm
  rw [← hSet]
  exact hF.preimage_comp (Option.map coordinate)

/-- Definability is closed under implication of predicates. -/
lemma definableImplies {ι : Type*} {P Q : (ι → ℝ) → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {x | P x})
    (hQ : (Set.univ : Set ℝ).Definable language {x | Q x}) :
    (Set.univ : Set ℝ).Definable language {x | P x → Q x} := by
  -- Write the implication as the union with the complement of its antecedent.
  classical
  convert hP.compl.union hQ using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]

/-- Definability is closed under conjunction of predicates. -/
lemma definableAnd {ι : Type*} {P Q : (ι → ℝ) → Prop}
    (hP : (Set.univ : Set ℝ).Definable language {x | P x})
    (hQ : (Set.univ : Set ℝ).Definable language {x | Q x}) :
    (Set.univ : Set ℝ).Definable language {x | P x ∧ Q x} := by
  -- The conjunction is the intersection of the two loci.
  exact hP.inter hQ

/-- A universal block over a finite real tuple preserves definability. -/
lemma definableForallTuple {ι κ : Type*} [Finite κ] {P : (ι → ℝ) → (κ → ℝ) → Prop}
    (h : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w ∘ Sum.inr)}) :
    (Set.univ : Set ℝ).Definable language {x | ∀ u, P x u} := by
  -- Eliminate the right-hand block of coordinates.
  simpa only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr] using h.forall_of_finite

/-- Existential quantification over one real preserves definability. -/
lemma definableExistsReal {ι : Type*} {P : (ι → ℝ) → ℝ → Prop}
    (h : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (Set.univ : Set ℝ).Definable language {x | ∃ r, P x r} := by
  -- A one-coordinate tuple supplies the real witness and conversely.
  convert h.exists_of_finite using 1
  ext x
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩, fun ⟨u, hu⟩ ↦ ⟨u (), hu⟩⟩

/-- Universal quantification over one real preserves definability. -/
lemma definableForallReal {ι : Type*} {P : (ι → ℝ) → ℝ → Prop}
    (h : (Set.univ : Set ℝ).Definable language {w | P (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (Set.univ : Set ℝ).Definable language {x | ∀ r, P x r} := by
  -- Test all one-coordinate tuples to test all real values.
  convert h.forall_of_finite using 1
  ext x
  simp only [Set.mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  exact ⟨fun hx u ↦ hx (u ()), fun hx r ↦ hx (fun _ ↦ r)⟩

/-- The Euclidean norm of a definable coordinate map is definable. -/
lemma definableNorm {ι κ : Type*} [Fintype κ] {x : (ι → ℝ) → κ → ℝ}
    (hx : (Set.univ : Set ℝ).DefinableMap language x) :
    (Set.univ : Set ℝ).DefinableFun language (fun w ↦ ‖WithLp.toLp 2 (x w)‖) := by
  -- The Euclidean norm is the gauge with exponent two.
  have hGauge := (definableGauge (id : κ → κ) two_pos).comp hx
  have hNorm (w : ι → ℝ) : ‖WithLp.toLp 2 (x w)‖ =
      (∑ i, |x w i| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    simp only [Real.norm_eq_abs, Real.rpow_two]
  simpa only [id_eq, hNorm] using hGauge

open scoped RealInnerProductSpace in
/-- The Euclidean inner product of definable coordinate maps is definable. -/
lemma definableInner {ι κ : Type*} [Fintype κ] {x y : (ι → ℝ) → κ → ℝ}
    (hx : (Set.univ : Set ℝ).DefinableMap language x)
    (hy : (Set.univ : Set ℝ).DefinableMap language y) :
    (Set.univ : Set ℝ).DefinableFun language
      (fun w ↦ ⟪WithLp.toLp 2 (x w), WithLp.toLp 2 (y w)⟫) := by
  -- In real coordinates the inner product is the sum of the products.
  simpa only [PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply]
    using definableSum (f := fun w i ↦ x w i * y w i) (fun i ↦ definableMul (hx i) (hy i))

end FixedRealPower
