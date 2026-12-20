/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InfimalConvolution.LinearImage
public import ReasLib.Analysis.Convex.RecessionFunction.LinearImage
public import ReasLib.Data.EReal.SMul
import ReasLib.Analysis.Convex.RecessionCone.Epigraph
import ReasLib.Analysis.Convex.RecessionCone.Calculus
public import ReasLib.Order.Monotone
import Mathlib.Algebra.Order.Interval.Set.Monoid
import Mathlib.Tactic.FinCases
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Topology.Semicontinuity.EReal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Choose

/-!
# Recession and attainment for infimal convolution

For a finite family of closed proper convex functions, a condition on
zero-sum tuples of recession directions ensures that infimal convolution
is closed and proper and attains its value at every point. Its recession
function is the infimal convolution of the component recession functions.
For two functions, strict positivity of the combined recession value on
nonzero opposite directions suffices.

Convolution with the indicator of a negated set gives an infimum over
translates of that set. Taking the set to be the nonnegative orthant
gives the greatest coordinatewise monotone minorant, with attained
infima under strict recession positivity on nonzero nonnegative directions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

open scoped BigOperators

/-- The recession cone of the real-height epigraph of a flattened block sum is the
epigraph of the corresponding sum of component recession functions, provided both
families avoid `⊥` and the original component epigraphs are convex. -/
lemma Set.rayRecessionCone_epigraph_blockSum {n m : Nat}
    {f f0_plus : Fin m → (Fin n → Real) → EReal}
    (hnotbot : ∀ i : Fin m, ∀ x, f i x ≠ (⊥ : EReal))
    (hnotbot0 : ∀ i : Fin m, ∀ x, f0_plus i x ≠ (⊥ : EReal))
    (hconv_i :
      ∀ i : Fin m,
        Convex Real (epigraph (Set.univ : Set (Fin n → Real)) (f i)))
    (hrec_i :
      ∀ i : Fin m,
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
          epigraph (Set.univ : Set (Fin n → Real)) (f0_plus i)) :
    let e := blockEquivFun (n := n) (m := m)
    let h : (Fin (m * n) → Real) → EReal :=
      fun x => Finset.univ.sum (fun i => f i ((e x) i))
    let h0_plus : (Fin (m * n) → Real) → EReal :=
      fun x => Finset.univ.sum (fun i => f0_plus i ((e x) i))
    Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin (m * n) → Real)) h) =
      epigraph (Set.univ : Set (Fin (m * n) → Real)) h0_plus := by
  intro e h h0_plus
  let eprod := e.prodCongr (LinearEquiv.refl ℝ ℝ)
  have himage (g : Fin m → (Fin n → Real) → EReal) :
      eprod '' epigraph Set.univ (fun x => ∑ i, g i (e x i)) =
        realEpigraph (fun x : Fin m → Fin n → Real => ∑ i, g i (x i)) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_realEpigraph.mpr (mem_epigraph_univ_iff.mp hq)
    · intro hp
      refine ⟨eprod.symm p, mem_epigraph_univ_iff.mpr ?_, eprod.apply_symm_apply p⟩
      change (∑ i, g i (e (e.symm p.1) i)) ≤ (p.2 : EReal)
      simpa only [e.apply_symm_apply] using (mem_realEpigraph.mp hp)
  apply eprod.injective.image_injective
  rw [← Set.rayRecessionCone_image_linearEquiv, himage f, himage f0_plus]
  exact Set.rayRecessionCone_realEpigraph_sum_pi hnotbot hnotbot0
    (by simpa only [epigraph_univ_eq_realEpigraph] using hconv_i)
    (by simpa only [epigraph_univ_eq_realEpigraph] using hrec_i)

private lemma blockSum_proper {n m : Nat} {f : Fin m → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    let e := blockEquivFun (n := n) (m := m)
    ProperConvexFunctionOn Set.univ (fun x => ∑ i, f i (e x i)) := by
  classical
  intro e
  have hcomponent : ∀ i, ProperConvexFunctionOn Set.univ (fun x => f i (e x i)) := by
    intro i
    let Aᵢ := (LinearMap.proj i).comp e.toLinearMap
    have hAᵢ : Function.Surjective Aᵢ := by
      intro y
      refine ⟨e.symm (fun j => if j = i then y else 0), ?_⟩
      simp [Aᵢ]
    exact properConvexFunctionOn_precomp_linearMap_surjective Aᵢ hAᵢ (hf i)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [EReal.coe_one, one_mul] using
      (convexFunctionOn_linearCombination_of_proper (n := m * n) (m := m)
        (f := fun i x => f i (e x i)) (lam := fun _ => (1 : Real))
        (hlam := fun _ => zero_le_one) (hf := hcomponent))
  · choose p hp using fun i => (hf i).2.1
    refine ⟨(e.symm (fun i => (p i).1), ∑ i, (p i).2), mem_epigraph_univ_iff.mpr ?_⟩
    rw [← ereal_sum_coe]
    exact Finset.sum_le_sum fun i _ => by
      simpa only [e.apply_symm_apply] using (mem_epigraph_univ_iff.mp (hp i))
  · intro x _
    exact EReal.finset_sum_ne_bot _ _ fun i _ => (hf i).2.2 _ (Set.mem_univ _)

/-- A flattened block sum of positively homogeneous proper convex functions is
positively homogeneous and proper convex. -/
lemma blockSum_posHom_proper {n m : Nat}
    {f0_plus : Fin m → (Fin n → Real) → EReal}
    (hpos_i : ∀ i : Fin m, PositivelyHomogeneous (f0_plus i))
    (hproper_i :
      ∀ i : Fin m,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f0_plus i)) :
    let e := blockEquivFun (n := n) (m := m)
    let h0_plus : (Fin (m * n) → Real) → EReal :=
      fun x => Finset.univ.sum (fun i => f0_plus i ((e x) i))
    PositivelyHomogeneous h0_plus ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin (m * n) → Real)) h0_plus := by
  intro e h0_plus
  refine ⟨?_, blockSum_proper hproper_i⟩
  intro x t ht
  calc
    h0_plus (t • x) = ∑ i, f0_plus i (t • e x i) := by
      simp only [h0_plus, map_smul, Pi.smul_apply]
    _ = ∑ i, (t : EReal) * f0_plus i (e x i) := by
      exact Finset.sum_congr rfl fun i _ => by
        simpa only [EReal.real_smul_def] using hpos_i i (e x i) t ht
    _ = t • h0_plus x := by
      rw [EReal.real_smul_def]
      exact (EReal.mul_finset_sum_of_nonneg_of_ne_top _ (EReal.coe_nonneg.mpr ht.le)
        (EReal.coe_ne_top t) _ _).symm

/-- For a nonempty finite family of closed proper convex functions with positively
homogeneous proper convex recession functions, assume that a tuple must have nonzero
sum whenever its total recession value is nonpositive and the total at its negation
is positive. The infimal convolution is then closed and proper convex and attains
every value. Its recession epigraph is the epigraph of the infimal convolution of
the component recession functions. -/
theorem infimalConvolutionFamily_closed_proper_convex_recession
    {n m : Nat}
    {f f0_plus : Fin m → (Fin n → Real) → EReal}
    (hclosed : ∀ i : Fin m, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i : Fin m, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hrec_i :
      ∀ i : Fin m,
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
          epigraph (Set.univ : Set (Fin n → Real)) (f0_plus i))
    (hpos_i : ∀ i : Fin m, PositivelyHomogeneous (f0_plus i))
    (hproper0_i :
      ∀ i : Fin m,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f0_plus i))
    (hzero :
      ∀ z : Fin m → (Fin n → Real),
        (Finset.univ.sum (fun i => f0_plus i (z i)) ≤ (0 : EReal)) →
        (Finset.univ.sum (fun i => f0_plus i (-(z i))) > (0 : EReal)) →
        (Finset.univ.sum (fun i => z i) ≠ (0 : Fin n → Real)))
    (hm : 0 < m) :
    let fInf : (Fin n → Real) → EReal := infimalConvolutionFamily f
    let fInf0_plus : (Fin n → Real) → EReal := infimalConvolutionFamily f0_plus
    ERealFunction.ClosedConvexFunction fInf ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fInf ∧
      (∀ x : Fin n → Real,
        ∃ x' : Fin m → (Fin n → Real),
          Finset.univ.sum (fun i => x' i) = x ∧
            fInf x = Finset.univ.sum (fun i => f i (x' i))) ∧
      Set.rayRecessionCone ℝ (epigraph Set.univ fInf) = epigraph Set.univ fInf0_plus := by
  classical
  let e := blockEquivFun (n := n) (m := m)
  let A := (sumLinearMapFun (n := n) (m := m)).comp e.toLinearMap
  let h : (Fin (m * n) → Real) → EReal := fun x => ∑ i, f i (e x i)
  let h0_plus : (Fin (m * n) → Real) → EReal := fun x => ∑ i, f0_plus i (e x i)
  have hproper_block : ProperConvexFunctionOn Set.univ h := blockSum_proper hproper
  have hclosed_block : ERealFunction.ClosedConvexFunction h := by
    refine ⟨hproper_block.1, ?_⟩
    exact lowerSemicontinuous_finset_sum_ereal Finset.univ (fun i x => f i (e x i))
      fun i _ => (hclosed i).2.comp
        ((continuous_apply i).comp e.toContinuousLinearEquiv.continuous)
  have hrec : Set.rayRecessionCone ℝ (epigraph Set.univ h) = epigraph Set.univ h0_plus :=
    Set.rayRecessionCone_epigraph_blockSum
      (fun i x => (hproper i).2.2 x (Set.mem_univ _))
      (fun i x => (hproper0_i i).2.2 x (Set.mem_univ _))
      (fun i => convex_epigraph_of_convexFunctionOn (hproper i).1) hrec_i
  have hpos_proper : PositivelyHomogeneous h0_plus ∧ ProperConvexFunctionOn Set.univ h0_plus :=
    blockSum_posHom_proper hpos_i hproper0_i
  have hA : ∀ z, h0_plus z ≤ 0 → h0_plus (-z) > 0 → A z ≠ 0 :=
    hA_from_hzero hzero
  have hmain := LinearMap.infimalImage_closed_proper_recession
    hclosed_block hproper_block hrec hpos_proper.1 hpos_proper.2 A hA
  have hAh_eq : imageUnderLinearMap A h = infimalConvolutionFamily f :=
    infimalConvolutionFamily_eq_Ah f
  have hAh0_eq : imageUnderLinearMap A h0_plus = infimalConvolutionFamily f0_plus :=
    infimalConvolutionFamily_eq_Ah f0_plus
  rw [hAh_eq, hAh0_eq] at hmain
  obtain ⟨hclosedInf, hproperInf, hrecInf, hAttain⟩ := hmain
  refine ⟨hclosedInf, hproperInf, ?_, hrecInf⟩
  intro x
  by_cases htop : infimalConvolutionFamily f x = ⊤
  · exact infimalConvolutionFamily_attains_of_eq_top ⟨⟨0, hm⟩⟩ x htop
  · obtain ⟨y, hy, hval⟩ := hAttain x htop
    exact ⟨e y, by simpa [A, sumLinearMapFun] using hy, hval⟩

open scoped Pointwise

/-- If the sum at each nonzero opposite pair is positive, then a pair with nonpositive
sum and positive sum at its negation cannot add to zero. -/
private lemma hzero_two
    {n : Nat} {f1_0_plus f2_0_plus : (Fin n → Real) → EReal}
    (hpos : ∀ z : Fin n → Real, z ≠ 0 → f1_0_plus z + f2_0_plus (-z) > (0 : EReal)) :
    ∀ z : Fin 2 → (Fin n → Real),
      (Finset.univ.sum (fun i =>
        (if i = 0 then f1_0_plus else f2_0_plus) (z i)) ≤ (0 : EReal)) →
      (Finset.univ.sum (fun i =>
        (if i = 0 then f1_0_plus else f2_0_plus) (-(z i))) > (0 : EReal)) →
      (Finset.univ.sum (fun i => z i) ≠ (0 : Fin n → Real)) := by
  classical
  intro z hzle hzgt hsum
  have hsum' : z 0 + z 1 = 0 := by
    simpa [Fin.sum_univ_two] using hsum
  have hz1 : z 1 = -z 0 := by
    have hsum'' : z 1 + z 0 = 0 := by
      simpa [add_comm] using hsum'
    exact eq_neg_of_add_eq_zero_left hsum''
  have hz0ne : z 0 ≠ 0 := by
    intro hz0
    have hz1zero : z 1 = 0 := by
      simp [hz0, hz1]
    have hzle' :
        f1_0_plus (0 : Fin n → Real) + f2_0_plus (0 : Fin n → Real) ≤ (0 : EReal) := by
      simpa [Fin.sum_univ_two, hz0, hz1zero] using hzle
    have hzgt' :
        f1_0_plus (0 : Fin n → Real) + f2_0_plus (0 : Fin n → Real) > (0 : EReal) := by
      simpa [Fin.sum_univ_two, hz0, hz1zero] using hzgt
    exact (not_lt_of_ge hzle') hzgt'
  have hzle' :
      f1_0_plus (z 0) + f2_0_plus (-z 0) ≤ (0 : EReal) := by
    simpa [Fin.sum_univ_two, hz1] using hzle
  have hzgt' : f1_0_plus (z 0) + f2_0_plus (-z 0) > (0 : EReal) :=
    hpos (z 0) hz0ne
  exact (not_lt_of_ge hzle') hzgt'

/-- For `Fin 2`, a decomposition `x = x' 0 + x' 1` rewrites the sum over the family
into the binary form. -/
private lemma extract_two_attainer
    {n : Nat} {f1 f2 : (Fin n → Real) → EReal}
    {x : Fin n → Real} {x' : Fin 2 → (Fin n → Real)}
    (hsum : Finset.univ.sum (fun i => x' i) = x) :
    Finset.univ.sum (fun i => (if i = 0 then f1 else f2) (x' i)) =
      f1 (x - x' 1) + f2 (x' 1) := by
  have hsum' : x' 0 + x' 1 = x := by
    simpa [Fin.sum_univ_two] using hsum
  have hx0 : x' 0 = x - x' 1 := by
    funext i
    have hsum_i : x' 0 i + x' 1 i = x i := by
      simpa using congrArg (fun f => f i) hsum'
    simpa using (eq_sub_of_add_eq hsum_i)
  simp [Fin.sum_univ_two, hx0]

/-- The infimal convolution of two closed proper convex functions is closed and proper convex
and attains every value if their positively homogeneous proper convex recession functions have
strictly positive total on each nonzero pair of opposite directions. -/
theorem infimal_convolution_closed_proper_of_recession_pos
    {n : Nat} {f1 f2 f1_0_plus f2_0_plus : (Fin n → Real) → EReal}
    (hclosed1 : ERealFunction.ClosedConvexFunction f1) (hclosed2 : ERealFunction.ClosedConvexFunction f2)
    (hproper1 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f1)
    (hproper2 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f2)
    (hpos :
      ∀ z : Fin n → Real, z ≠ 0 → f1_0_plus z + f2_0_plus (-z) > (0 : EReal))
    (hrec1 :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) f1) =
        epigraph (Set.univ : Set (Fin n → Real)) f1_0_plus)
    (hrec2 :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) f2) =
        epigraph (Set.univ : Set (Fin n → Real)) f2_0_plus)
    (hpos1 : PositivelyHomogeneous f1_0_plus)
    (hpos2 : PositivelyHomogeneous f2_0_plus)
    (hproper0_1 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f1_0_plus)
    (hproper0_2 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f2_0_plus) :
    ERealFunction.ClosedConvexFunction (infimal_convolution f1 f2) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (infimal_convolution f1 f2) ∧
      (∀ x : Fin n → Real,
        ∃ y : Fin n → Real, infimal_convolution f1 f2 x = f1 (x - y) + f2 y) := by
  classical
  let f : Fin 2 → (Fin n → Real) → EReal := fun i => if i = 0 then f1 else f2
  let f0 : Fin 2 → (Fin n → Real) → EReal := fun i =>
    if i = 0 then f1_0_plus else f2_0_plus
  have hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i) := by
    intro i
    fin_cases i
    · simpa [f] using hclosed1
    · simpa [f] using hclosed2
  have hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i) := by
    intro i
    fin_cases i
    · simpa [f] using hproper1
    · simpa [f] using hproper2
  have hzero :
      ∀ z : Fin 2 → (Fin n → Real),
        (Finset.univ.sum (fun i => f0 i (z i)) ≤ (0 : EReal)) →
        (Finset.univ.sum (fun i => f0 i (-(z i))) > (0 : EReal)) →
        (Finset.univ.sum (fun i => z i) ≠ (0 : Fin n → Real)) := by
    intro z hzle hzgt
    have hzle' :
        Finset.univ.sum (fun i =>
          (if i = 0 then f1_0_plus else f2_0_plus) (z i)) ≤ (0 : EReal) := by
      simpa [f0] using hzle
    have hzgt' :
        Finset.univ.sum (fun i =>
          (if i = 0 then f1_0_plus else f2_0_plus) (-(z i))) > (0 : EReal) := by
      simpa [f0] using hzgt
    exact hzero_two (f1_0_plus := f1_0_plus) (f2_0_plus := f2_0_plus) hpos z hzle' hzgt'
  have hrec :
      ∀ i : Fin 2,
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
          epigraph (Set.univ : Set (Fin n → Real)) (f0 i) := by
    intro i
    fin_cases i
    · simpa [f, f0] using hrec1
    · simpa [f, f0] using hrec2
  have hpos_i : ∀ i : Fin 2, PositivelyHomogeneous (f0 i) := by
    intro i
    fin_cases i
    · simpa [f0] using hpos1
    · simpa [f0] using hpos2
  have hproper0_i :
      ∀ i : Fin 2, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f0 i) := by
    intro i
    fin_cases i
    · simpa [f0] using hproper0_1
    · simpa [f0] using hproper0_2
  have h :=
    infimalConvolutionFamily_closed_proper_convex_recession (f := f) (f0_plus := f0)
      hclosed hproper hrec hpos_i hproper0_i hzero (by decide : 0 < (2 : Nat))
  have h' :
      ERealFunction.ClosedConvexFunction (infimalConvolutionFamily f) ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (infimalConvolutionFamily f) ∧
        (∀ x : Fin n → Real,
          ∃ x' : Fin 2 → (Fin n → Real),
            Finset.univ.sum (fun i => x' i) = x ∧
              infimalConvolutionFamily f x =
                Finset.univ.sum (fun i => f i (x' i))) :=
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hEq : infimalConvolutionFamily f = infimal_convolution f1 f2 := by
    symm
    simpa [f] using
      (infimal_convolution_eq_family_two f1 f2)
  refine ⟨?_, ?_, ?_⟩
  · simpa [hEq] using h'.1
  · simpa [hEq] using h'.2.1
  · intro x
    obtain ⟨x', hsum, hEqInf⟩ := h'.2.2 x
    refine ⟨x' 1, ?_⟩
    have hsum' :
        Finset.univ.sum (fun i => (if i = 0 then f1 else f2) (x' i)) =
          f1 (x - x' 1) + f2 (x' 1) :=
      extract_two_attainer (f1 := f1) (f2 := f2) (x := x) (x' := x') hsum
    have hEqInf' :
        infimalConvolutionFamily f x = f1 (x - x' 1) + f2 (x' 1) := by
      have hEqInf'' :
          infimalConvolutionFamily f x =
            Finset.univ.sum (fun i => (if i = 0 then f1 else f2) (x' i)) := by
        simpa [f] using hEqInf
      simpa [hsum'] using hEqInf''
    simpa [hEq] using hEqInf'

/-- The indicator of the negative recession cone of a convex set is positively homogeneous
and proper convex. -/
private lemma indicator_recession_posHom_proper {n : Nat} {C : Set (Fin n → Real)}
    (hCconvex : Convex Real C) :
    PositivelyHomogeneous (extendedIndicator (-Set.rayRecessionCone ℝ C)) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (extendedIndicator (-Set.rayRecessionCone ℝ C)) := by
  classical
  have hconv : Convex Real (-Set.rayRecessionCone ℝ C) := by
    have hconv' : Convex Real (Set.rayRecessionCone ℝ C) :=
      recessionCone_convex (C := C) hCconvex
    simpa using hconv'.neg
  have hne : Set.Nonempty (-Set.rayRecessionCone ℝ C) := by
    refine ⟨0, ?_⟩
    have hzero : (0 : Fin n → Real) ∈ Set.rayRecessionCone ℝ C :=
      Set.zero_mem_rayRecessionCone
    simpa using hzero
  have hproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
        (extendedIndicator (-Set.rayRecessionCone ℝ C)) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hconv hne
  have hpos : PositivelyHomogeneous (extendedIndicator (-Set.rayRecessionCone ℝ C)) := by
    intro x t ht
    by_cases hx : x ∈ -Set.rayRecessionCone ℝ C
    · have hxR : -x ∈ Set.rayRecessionCone ℝ C := by simpa using hx
      have hxR' : -(t • x) ∈ Set.rayRecessionCone ℝ C := by
        have hsmul :
            t • (-x) ∈ Set.rayRecessionCone ℝ C :=
          Set.smul_mem_rayRecessionCone hxR ht.le
        simpa [smul_neg] using hsmul
      have hx' : t • x ∈ -Set.rayRecessionCone ℝ C := by
        simpa using hxR'
      rw [extendedIndicator_of_mem hx, extendedIndicator_of_mem hx']
      simp
    · have hx' : t • x ∉ -Set.rayRecessionCone ℝ C := by
        intro hx'
        have hxR : -(t • x) ∈ Set.rayRecessionCone ℝ C := by simpa using hx'
        have htinv : 0 < t⁻¹ := inv_pos.2 ht
        have hxR' :
            t⁻¹ • (-(t • x)) ∈ Set.rayRecessionCone ℝ C :=
          Set.smul_mem_rayRecessionCone hxR htinv.le
        have htne : t ≠ 0 := ne_of_gt ht
        have hxR'' : -x ∈ Set.rayRecessionCone ℝ C := by
          simpa [smul_smul, htne, inv_mul_cancel, mul_comm, mul_left_comm, mul_assoc,
            smul_neg] using hxR'
        exact hx (by simpa using hxR'')
      have htop1 : extendedIndicator (-Set.rayRecessionCone ℝ C) x = (⊤ : EReal) := by
        exact extendedIndicator_of_not_mem hx
      have htop2 : extendedIndicator (-Set.rayRecessionCone ℝ C) (t • x) = (⊤ : EReal) := by
        exact extendedIndicator_of_not_mem hx'
      have ht' : (0 : EReal) < (t : EReal) := (EReal.coe_pos).2 ht
      rw [EReal.real_smul_def]
      calc
        extendedIndicator (-Set.rayRecessionCone ℝ C) (t • x) = (⊤ : EReal) := htop2
        _ = (t : EReal) * (⊤ : EReal) := by
          symm
          exact EReal.mul_top_of_pos ht'
        _ = (t : EReal) * extendedIndicator (-Set.rayRecessionCone ℝ C) x := by
          simp [htop1]
  exact ⟨hpos, hproper⟩

/-- On nonzero directions, the sum of the indicator of the negative recession cone and
the recession function at the opposite direction is positive if the latter is positive
on the nonzero directions of the recession cone. -/
private lemma indicator_recession_hpos_from_noCommon
    {n : Nat} {f0_plus : (Fin n → Real) → EReal} {C : Set (Fin n → Real)}
    (hproper0 : ProperConvexFunctionOn Set.univ f0_plus)
    (hnoCommon : ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ C → f0_plus z > 0) :
    ∀ z, z ≠ 0 → extendedIndicator (-Set.rayRecessionCone ℝ C) z + f0_plus (-z) > 0 := by
  intro z hz
  by_cases hzrec : z ∈ -Set.rayRecessionCone ℝ C
  · rw [extendedIndicator_of_mem hzrec, zero_add]
    exact hnoCommon (-z) (neg_ne_zero.mpr hz) (by simpa using hzrec)
  · rw [extendedIndicator_of_not_mem hzrec,
      EReal.top_add_of_ne_bot (hproper0.2.2 (-z) (Set.mem_univ _))]
    exact EReal.zero_lt_top

/-- For a nonempty closed convex set `C`, the infimal convolution of the indicator of `-C`
with a closed proper convex function is the infimum over each translate `C + x`.
If the positively homogeneous proper convex recession function is strictly positive on the
nonzero recession directions of `C`, the infimum is attained everywhere and the resulting
function is convex and lower semicontinuous. -/
theorem infimal_convolution_extendedIndicator_neg_attains
    {n : Nat} {f f0_plus : (Fin n → Real) → EReal} {C : Set (Fin n → Real)}
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hrec2 :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) =
        epigraph (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos2 : PositivelyHomogeneous f0_plus)
    (hproper0_2 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hCne : Set.Nonempty C) (hCclosed : IsClosed C) (hCconvex : Convex Real C)
    (hnoCommon :
      ∀ z : Fin n → Real, z ≠ 0 →
        z ∈ Set.rayRecessionCone ℝ C →
        f0_plus z > (0 : EReal)) :
    infimal_convolution (extendedIndicator (-C)) f =
        (fun x =>
          sInf { z : EReal |
            ∃ y : Fin n → Real, y ∈ Set.image (fun c => c + x) C ∧ z = f y }) ∧
      ERealFunction.ClosedConvexFunction (infimal_convolution (extendedIndicator (-C)) f) ∧
      (∀ x : Fin n → Real,
        ∃ y : Fin n → Real,
          y ∈ Set.image (fun c => c + x) C ∧
            infimal_convolution (extendedIndicator (-C)) f x = f y) := by
  classical
  have hneg : (-C).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    exact ⟨-c, by simpa using hc⟩
  have hneg_closed : IsClosed (-C) := hCclosed.neg
  have hInd := ERealFunction.closedConvexFunction_extendedIndicator hneg_closed hCconvex.neg
  have hIndProper :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hCconvex.neg hneg
  have hInd0 := indicator_recession_posHom_proper (n := n) (C := C) hCconvex
  have hpos :
      ∀ z : Fin n → Real, z ≠ 0 →
        extendedIndicator (-Set.rayRecessionCone ℝ C) z + f0_plus (-z) > (0 : EReal) :=
    indicator_recession_hpos_from_noCommon (f0_plus := f0_plus) (C := C) hproper0_2 hnoCommon
  have hrec1 :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (extendedIndicator (-C))) =
        epigraph (Set.univ : Set (Fin n → Real))
          (extendedIndicator (-Set.rayRecessionCone ℝ C)) := by
    have hcone : Set.rayRecessionCone ℝ (-C) = -Set.rayRecessionCone ℝ C := by
      ext z
      exact recessionCone_neg_set_iff C z
    rw [epigraph_univ_eq_realEpigraph, epigraph_univ_eq_realEpigraph,
      Set.rayRecessionCone_realEpigraph_extendedIndicator hneg, hcone]
  have hmain :=
    infimal_convolution_closed_proper_of_recession_pos
      (f1 := extendedIndicator (-C)) (f2 := f)
      (f1_0_plus := extendedIndicator (-Set.rayRecessionCone ℝ C)) (f2_0_plus := f0_plus)
      hInd hclosed hIndProper hproper hpos hrec1 hrec2 hInd0.1 hpos2 hInd0.2 hproper0_2
  refine ⟨?_, ?_, ?_⟩
  · funext x
    simpa using
      (infimal_convolution_extendedIndicator_neg_eq_sInf_translate (C := C)
        (fun y => hproper.2.2 y (Set.mem_univ _)) x)
  · exact hmain.1
  · intro x
    obtain ⟨y, hy⟩ := hmain.2.2 x
    set S : Set EReal :=
      { z : EReal | ∃ y : Fin n → Real, y ∈ Set.image (fun c => c + x) C ∧ z = f y }
    have hsInf :
        infimal_convolution (extendedIndicator (-C)) f x = sInf S := by
      simpa [S] using
        (infimal_convolution_extendedIndicator_neg_eq_sInf_translate (C := C)
          (fun y => hproper.2.2 y (Set.mem_univ _)) x)
    by_cases hyC : x - y ∈ -C
    · have hyC' : y - x ∈ C := by
        have : -(x - y) ∈ C := by simpa using hyC
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      have hyCx : y ∈ Set.image (fun c => c + x) C := by
        refine ⟨y - x, hyC', ?_⟩
        simp [sub_eq_add_neg, add_comm]
      have hy' :
          infimal_convolution (extendedIndicator (-C)) f x = f y := by
        simpa [extendedIndicator_of_mem hyC] using hy
      exact ⟨y, hyCx, hy'⟩
    · have hne_bot : f y ≠ (⊥ : EReal) := hproper.2.2 y (by simp)
      have htop' : (⊤ : EReal) + f y = (⊤ : EReal) := EReal.top_add_of_ne_bot hne_bot
      have htop :
          infimal_convolution (extendedIndicator (-C)) f x = (⊤ : EReal) := by
        have htop'' :
            infimal_convolution (extendedIndicator (-C)) f x =
              (⊤ : EReal) + f y := by
          simpa [extendedIndicator_of_not_mem hyC] using hy
        simpa [htop'] using htop''
      rcases hCne with ⟨c, hc⟩
      have hmem : c + x ∈ Set.image (fun c => c + x) C := ⟨c, hc, rfl⟩
      have hle : sInf S ≤ f (c + x) :=
        sInf_le ⟨c + x, hmem, rfl⟩
      have hsInf' : sInf S = (⊤ : EReal) := by
        simpa [htop] using hsInf.symm
      have htop_le : (⊤ : EReal) ≤ f (c + x) := by
        simpa [hsInf'] using hle
      have hfy : f (c + x) = (⊤ : EReal) := (top_le_iff).1 htop_le
      exact ⟨c + x, hmem, by simp [htop, hfy]⟩

/-- Every recession direction of the nonnegative orthant is nonnegative. -/
private lemma recessionCone_nonnegOrthant_subset {n : Nat} :
    Set.rayRecessionCone ℝ (Set.Ici (0 : Fin n → Real)) ⊆ Set.Ici (0 : Fin n → Real) := by
  intro z hz
  have h := Set.mem_rayRecessionCone_iff.mp hz (show (0 : Fin n → Real) ∈ Set.Ici 0 from
    by simp) 1 zero_le_one
  simpa using h

/-- Strict positivity on nonzero nonnegative directions gives strict positivity on the
nonzero recession directions of the nonnegative orthant. -/
private lemma hnoCommon_of_hnoNonneg {n : Nat} {f0_plus : (Fin n → Real) → EReal}
    (h : ∀ z : Fin n → Real, z ≠ 0 → (∀ i, 0 ≤ z i) → f0_plus z > 0) :
    ∀ z, z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (Set.Ici (0 : Fin n → Real)) → f0_plus z > 0 :=
  fun z hz hrec => h z hz (recessionCone_nonnegOrthant_subset hrec)

/-- The values above a point are the values on the translate of the nonnegative orthant. -/
private lemma coordinatewiseInfSet_eq_translate {n : Nat} {f : (Fin n → Real) → EReal}
    (x : Fin n → Real) :
    upperSetValues f x =
      { z : EReal | ∃ y ∈ Set.image (fun c => c + x) (Set.Ici (0 : Fin n → Real)),
        z = f y } := by
  rw [Set.image_add_const_Ici, zero_add]
  rfl

/-- If the positively homogeneous proper convex recession function of a closed proper convex
function is strictly positive on nonzero nonnegative directions, then its infimum over every
coordinatewise upper set is attained. The resulting function is closed and proper convex and
is the greatest coordinatewise monotone minorant. -/
theorem coordinatewiseInfimum_closed_proper_convex
    {n : Nat} {f f0_plus : (Fin n → Real) → EReal}
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hrec2 :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) =
        epigraph (Set.univ : Set (Fin n → Real)) f0_plus)
    (hpos2 : PositivelyHomogeneous f0_plus)
    (hproper0_2 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus)
    (hnoNonneg :
      ∀ z : Fin n → Real, z ≠ 0 → (∀ i, 0 ≤ z i) → f0_plus z > (0 : EReal)) :
    let g : (Fin n → Real) → EReal :=
      fun x => sInf (upperSetValues f x)
    ERealFunction.ClosedConvexFunction g ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) g ∧
      (∀ x : Fin n → Real, ∃ y : Fin n → Real, x ≤ y ∧ g x = f y) ∧
      (∀ x : Fin n → Real, g x ≤ f x) ∧
      Monotone g ∧
      (∀ h : (Fin n → Real) → EReal,
        (∀ x : Fin n → Real, h x ≤ f x) → Monotone h →
          ∀ x : Fin n → Real, h x ≤ g x) := by
  let g : (Fin n → Real) → EReal := fun x => sInf (upperSetValues f x)
  have hle : ∀ x, g x ≤ f x := sInf_upperSetValues_le
  have hmono : Monotone g := monotone_sInf_upperSetValues
  let C : Set (Fin n → Real) := Set.Ici 0
  obtain ⟨hEq, hclosedInf, hAttain⟩ :=
    infimal_convolution_extendedIndicator_neg_attains (C := C)
      hclosed hproper hrec2 hpos2 hproper0_2
      Set.nonempty_Ici isClosed_Ici (convex_Ici 0) (hnoCommon_of_hnoNonneg hnoNonneg)
  have hg : infimal_convolution (extendedIndicator (-C)) f = g := by
    rw [hEq]
    funext x
    rw [show g x = sInf (upperSetValues f x) from rfl, coordinatewiseInfSet_eq_translate]
  have hclosed_g : ERealFunction.ClosedConvexFunction g := hg ▸ hclosedInf
  have hattain : ∀ x, ∃ y, x ≤ y ∧ g x = f y := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hAttain x
    change y ∈ (fun c => c + x) '' Set.Ici 0 at hy
    rw [Set.image_add_const_Ici, zero_add] at hy
    exact ⟨y, hy, hg ▸ hxy⟩
  have hproper_g : ProperConvexFunctionOn Set.univ g := by
    refine ⟨hclosed_g.1, ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hproper.2.1
      exact ⟨p, mem_epigraph_univ_iff.2 ((hle p.1).trans (mem_epigraph_univ_iff.1 hp))⟩
    · intro x _
      obtain ⟨y, _, hy⟩ := hattain x
      rw [hy]
      exact hproper.2.2 y (Set.mem_univ _)
  exact ⟨hclosed_g, hproper_g, hattain, hle, hmono, fun _ hminor hmon =>
    le_sInf_upperSetValues_of_monotone hminor hmon⟩
