/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.LinearAlgebra.AffineMap
import Mathlib.Data.EReal.BigOperators
import ReasLib.Analysis.Convex.AffineFunction
import ReasLib.Analysis.Convex.EpigraphInterior
import ReasLib.Analysis.Convex.FunctionOnOperations
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.Orthant
import ReasLib.Analysis.Convex.UpperImage
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternatives for convex inequality systems

For a nonempty finite family of proper convex functions finite on the relative
interior of a convex constraint set, either all the inequalities are strictly
feasible at a common point or a nonzero nonnegative multiplier vector gives a
weighted sum that is nonnegative on the entire constraint set. The certificate
comes from separating the upper image from the open negative orthant.

The module also treats systems with strict and weak blocks. It relates
certificates for shifted inequalities to certificates with a positive
multiplier in the strict block, and constructs certificates from affine
support functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 21.
-/

public section

open scoped BigOperators Matrix

namespace ConvexInequality

/-- If `C = ∅` and `0 < m`, then a nontrivial nonnegative
multiplier certificate exists because the pointwise inequality is vacuous. -/
private theorem exists_certificate_of_eq_empty {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hm : 0 < m)
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hCempty : C = ∅) :
    ∃ l : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ l i) ∧
        (∃ i : Fin m, l i ≠ 0) ∧
          (∀ x, x ∈ C →
            (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x) := by
  -- Choose one coordinate (possible since `m > 0`) and set that multiplier to `1`.
  obtain ⟨i0⟩ : Nonempty (Fin m) := (Fin.pos_iff_nonempty.mp hm)
  refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_, ?_⟩
  · -- The chosen multiplier vector is coordinatewise nonnegative.
    intro i
    by_cases hi : i = i0
    · simp [hi]
    · simp [hi]
  · -- The distinguished coordinate is nonzero, so the vector is nontrivial.
    refine ⟨i0, ?_⟩
    simp
  · -- On the empty set, the universal inequality holds vacuously.
    intro x hxC
    simp [hCempty] at hxC

/-- A nonzero nonnegative multiplier certificate on `C` excludes strict feasibility on `C`. -/
theorem not_strictFeasible_of_weightedSum_certificate {X : Type*} {m : ℕ}
    (C : Set (X))
    (f : Fin m → (X) → EReal)
    (hcert :
      ∃ l : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ l i) ∧
          (∃ i : Fin m, l i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x)) :
    ¬ (∃ x, x ∈ C ∧ ∀ i : Fin m, f i x < (0 : EReal)) := by
  intro hstrict
  rcases hcert with ⟨l, hl_nonneg, hl_nontriv, hsum_nonneg_on_C⟩
  rcases hstrict with ⟨x, hxC, hxstrict⟩
  rcases hl_nontriv with ⟨i0, hi0ne⟩
  have hi0pos : 0 < l i0 :=
    lt_of_le_of_ne (hl_nonneg i0) (by simpa [eq_comm] using hi0ne)
  -- The distinguished summand is strictly negative.
  have hterm_i0_lt : ((l i0 : ℝ) : EReal) * f i0 x < 0 := by
    have hfi0neg : f i0 x < (0 : EReal) := hxstrict i0
    rcases (EReal.exists (p := fun z : EReal => z = f i0 x)).1 (by exact ⟨f i0 x, rfl⟩) with
      hbot | htop | hcoe
    · have hfi0bot : f i0 x = (⊥ : EReal) := by simpa [eq_comm] using hbot
      rw [hfi0bot, EReal.coe_mul_bot_of_pos hi0pos]
      simp
    · exfalso
      have hfi0top : f i0 x = (⊤ : EReal) := by simpa [eq_comm] using htop
      simp [hfi0top] at hfi0neg
    · rcases hcoe with ⟨r, hr⟩
      have hrneg : r < 0 := by
        have : ((r : ℝ) : EReal) < 0 := by simpa [hr] using hfi0neg
        exact (EReal.coe_lt_coe_iff).1 this
      have hmulR : l i0 * r < 0 := mul_neg_of_pos_of_neg hi0pos hrneg
      have hmulE : (((l i0 * r : ℝ) : EReal) < 0) := by exact_mod_cast hmulR
      simpa [hr, EReal.coe_mul] using hmulE
  let term : Fin m → EReal := fun i => ((l i : ℝ) : EReal) * f i x
  -- Every summand is nonpositive because `lᵢ ≥ 0` and `fᵢ(x) < 0`.
  have hterm_nonpos : ∀ i : Fin m, term i ≤ 0 := by
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hl_nonneg i) (hxstrict i).le
  have hsum_erase_nonpos : Finset.sum (Finset.univ.erase i0) term ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro j hj
    exact hterm_nonpos j
  -- Hence the whole sum is bounded above by the strictly negative distinguished summand.
  have hsum_le_term : Finset.sum Finset.univ term ≤ term i0 := by
    have hsum_split : term i0 + Finset.sum (Finset.univ.erase i0) term = Finset.sum Finset.univ term := by
      simpa [term, add_comm, add_left_comm, add_assoc] using
        (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m))) (a := i0) (f := term) (by simp))
    have haux : term i0 + Finset.sum (Finset.univ.erase i0) term ≤ term i0 + 0 :=
      add_le_add_right hsum_erase_nonpos (term i0)
    calc
      Finset.sum Finset.univ term = term i0 + Finset.sum (Finset.univ.erase i0) term := by
        exact hsum_split.symm
      _ ≤ term i0 + 0 := haux
      _ = term i0 := by simp
  have hsum_lt_zero : Finset.sum Finset.univ term < 0 :=
    lt_of_le_of_lt hsum_le_term (by simpa [term] using hterm_i0_lt)
  -- This contradicts the certificate inequality at the strict-feasible point.
  exact (not_lt_of_ge (hsum_nonneg_on_C x hxC)) (by simpa [term] using hsum_lt_zero)

/-- If no point in `ri C` satisfies all strict inequalities,
then the real upper-image of `(f i).toReal` over `ri C` is disjoint from the open negative orthant. -/
private theorem disjoint_upperImage_openNegativeOrthant {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      ∀ i, euclideanRelativeInterior_fin n C ⊆ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))
    (hNotStrictRi :
      ¬ (∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ i : Fin m, f i x < (0 : EReal))) :
    Disjoint
      {u : Fin m → ℝ | ∃ x ∈ euclideanRelativeInterior_fin n C, ∀ i : Fin m, (f i x).toReal ≤ u i}
      {u : Fin m → ℝ | ∀ i : Fin m, u i < 0} := by
  -- Any `u` in the intersection would force a strict-feasible `x ∈ ri C`, contradiction.
  refine Set.disjoint_left.2 ?_
  intro u huUpper huNeg
  rcases huUpper with ⟨x, hxri, hxUpper⟩
  have hxStrict : ∀ i : Fin m, f i x < (0 : EReal) := by
    intro i
    have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := (hdom_ri i) hxri
    have hneTop : f i x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top hxDom
    have hproperFinite :
        ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i) ∧
          Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) ∧
            ∀ x' ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i),
              f i x' ≠ ⊥ ∧ f i x' ≠ ⊤ :=
      (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
        (Set.univ : Set (Fin n → ℝ)) (f i)).1 (hf i)
    have hneBot : f i x ≠ (⊥ : EReal) := (hproperFinite.2.2 x hxDom).1
    have htoRealLt : (f i x).toReal < 0 := lt_of_le_of_lt (hxUpper i) (huNeg i)
    have htoRealLtE : (((f i x).toReal : ℝ) : EReal) < (0 : EReal) := by
      exact_mod_cast htoRealLt
    have hcoe : (((f i x).toReal : ℝ) : EReal) = f i x := EReal.coe_toReal hneTop hneBot
    simpa [hcoe] using htoRealLtE
  exact hNotStrictRi ⟨x, hxri, hxStrict⟩

/-- An oriented separator yields a nonnegative nontrivial real
multiplier certificate on `ri C`. -/
private theorem exists_real_certificate_of_separator {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → EReal)
    (U O : Set (Fin m → ℝ))
    (hUdef :
      U = {u : Fin m → ℝ | ∃ x ∈ euclideanRelativeInterior_fin n C,
        ∀ i : Fin m, (f i x).toReal ≤ u i})
    (hOdef : O = {u : Fin m → ℝ | ∀ i : Fin m, u i < 0})
    (b : Fin m → ℝ) (β : ℝ)
    (hb_ne_zero : b ≠ 0)
    (hU_lower : ∀ x ∈ U, β ≤ x ⬝ᵥ b)
    (hO_upper : ∀ x ∈ O, x ⬝ᵥ b ≤ β) :
    ∃ l : Fin m → ℝ,
      (∀ i : Fin m, 0 ≤ l i) ∧
        (∃ i : Fin m, l i ≠ 0) ∧
          (∀ x ∈ euclideanRelativeInterior_fin n C,
            0 ≤ ∑ i : Fin m, l i * (f i x).toReal) := by
  have hO : ∀ x : Fin m → ℝ, (∀ i, x i < 0) → x ⬝ᵥ b ≤ β := by
    intro x hx
    apply hO_upper x
    rwa [hOdef]
  have hb_nonneg := nonneg_coefficients_of_le_on_openNegativeOrthant b β hO
  have hβ_nonneg := nonneg_bound_of_le_on_openNegativeOrthant b β hO hb_ne_zero hb_nonneg
  refine ⟨b, hb_nonneg, ?_, ?_⟩
  · have hnotall : ¬ (∀ i : Fin m, b i = 0) := by
      intro hall
      apply hb_ne_zero
      funext i
      exact hall i
    exact not_forall.mp hnotall
  · intro x hxri
    -- Evaluate the separator inequality on `uₓ i = (f i x).toReal`.
    let u : Fin m → ℝ := fun i => (f i x).toReal
    have hu_mem : u ∈ U := by
      rw [hUdef]
      refine ⟨x, hxri, ?_⟩
      intro i
      exact le_rfl
    have hβ_le : β ≤ u ⬝ᵥ b := hU_lower u hu_mem
    have hdot_nonneg : 0 ≤ u ⬝ᵥ b := le_trans hβ_nonneg hβ_le
    have hdot_eq : u ⬝ᵥ b = ∑ i : Fin m, b i * (f i x).toReal := by
      unfold dotProduct
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    simpa [hdot_eq] using hdot_nonneg

/-- For proper convex functions on the whole coordinate space, nonnegativity of a
real weighted sum of their real parts on a common subset of their effective domains
gives the corresponding extended-real weighted-sum inequality on that subset. -/
theorem weightedSum_nonneg_of_toReal_on {n m : ℕ}
    (S : Set (Fin n → ℝ))
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      ∀ i, S ⊆ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))
    (l : Fin m → ℝ)
    (hreal :
      ∀ x ∈ S,
        0 ≤ ∑ i : Fin m, l i * (f i x).toReal) :
    ∀ x ∈ S,
      (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x := by
  intro x hxS
  have hrealE :
      (((0 : ℝ) : EReal) ≤ (((∑ i : Fin m, l i * (f i x).toReal) : ℝ) : EReal)) := by
    exact_mod_cast hreal x hxS
  have hsum_eq :
      (((∑ i : Fin m, l i * (f i x).toReal) : ℝ) : EReal) =
        ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x := by
    calc
      (((∑ i : Fin m, l i * (f i x).toReal) : ℝ) : EReal)
          = ∑ i : Fin m, (((l i * (f i x).toReal : ℝ) : EReal)) := by
              exact EReal.coe_finsetSum Finset.univ (fun i : Fin m => l i * (f i x).toReal)
      _ = ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) := (hdom i) hxS
            have hneTop : f i x ≠ (⊤ : EReal) := mem_effectiveDomain_imp_ne_top hxDom
            have hproperFinite :
                ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i) ∧
                  Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) ∧
                    ∀ x' ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i),
                      f i x' ≠ ⊥ ∧ f i x' ≠ ⊤ :=
              (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
                (Set.univ : Set (Fin n → ℝ)) (f i)).1 (hf i)
            have hneBot : f i x ≠ (⊥ : EReal) := (hproperFinite.2.2 x hxDom).1
            have hterm :
                (((l i * (f i x).toReal : ℝ) : EReal)) =
                  ((l i : EReal) * (((f i x).toReal : ℝ) : EReal)) := by
              exact EReal.coe_mul _ _
            calc
              (((l i * (f i x).toReal : ℝ) : EReal))
                  = ((l i : EReal) * (((f i x).toReal : ℝ) : EReal)) := hterm
              _ = ((l i : EReal) * f i x) := by
                    rw [EReal.coe_toReal hneTop hneBot]
  simpa [hsum_eq] using hrealE

/-- For a nonempty convex set `C`, a nonnegative weighted sum of proper convex
functions on its relative interior stays nonnegative on all of `C`, provided every
function is finite on the relative interior and the weights are nonnegative. -/
theorem weightedSum_nonneg_on_of_on_relativeInterior {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (hCne : C.Nonempty)
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      ∀ i, euclideanRelativeInterior_fin n C ⊆ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i))
    (l : Fin m → ℝ)
    (hl_nonneg : ∀ i : Fin m, 0 ≤ l i)
    (hriE :
      ∀ x ∈ euclideanRelativeInterior_fin n C,
        (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x) :
    ∀ x ∈ C,
      (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x := by
  let g : (Fin n → ℝ) → EReal := fun x => ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x
  -- Build convexity of the weighted sum from proper convexity of each summand.
  have hgOn : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
    simpa [g] using convexFunctionOn_linearCombination_of_proper (n := n) (m := m) (lam := l)
      hl_nonneg hf
  have hg : ConvexFunction g := by
    simpa [ConvexFunction] using hgOn
  let D : Set (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm '' C
  have hDconv : Convex ℝ D := by
    simpa [D] using hC.linear_image ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap)
  have hDne : D.Nonempty := by
    rcases hCne with ⟨x, hxC⟩
    exact ⟨(EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x, ⟨x, hxC, rfl⟩⟩
  have hriConv : Convex ℝ (euclideanRelativeInterior n D) :=
    convex_euclideanRelativeInterior n D hDconv
  have hriFinite :
      ∀ y ∈ euclideanRelativeInterior n D,
        g (y : Fin n → ℝ) ≠ (⊤ : EReal) ∧ g (y : Fin n → ℝ) ≠ (⊥ : EReal) := by
    intro y hyri
    have hxriFin : (y : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n C :=
      (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := (y : Fin n → ℝ))).2
        (by simpa [D] using hyri)
    have hEqCoe :
        g (y : Fin n → ℝ) = (((∑ i : Fin m, l i * (f i (y : Fin n → ℝ)).toReal) : ℝ) : EReal) := by
      calc
        g (y : Fin n → ℝ)
            = ∑ i : Fin m, ((l i : ℝ) : EReal) * f i (y : Fin n → ℝ) := by
                rfl
        _ = ∑ i : Fin m, (((l i * (f i (y : Fin n → ℝ)).toReal : ℝ) : EReal)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hyDom : (y : Fin n → ℝ) ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i) :=
                (hdom_ri i) hxriFin
              have hneTop : f i (y : Fin n → ℝ) ≠ (⊤ : EReal) :=
                mem_effectiveDomain_imp_ne_top hyDom
              have hproperFinite :
                  ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i) ∧
                    Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) ∧
                      ∀ x' ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i),
                        f i x' ≠ ⊥ ∧ f i x' ≠ ⊤ :=
                (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
                  (Set.univ : Set (Fin n → ℝ)) (f i)).1 (hf i)
              have hneBot : f i (y : Fin n → ℝ) ≠ (⊥ : EReal) :=
                (hproperFinite.2.2 (y : Fin n → ℝ) hyDom).1
              have hterm :
                  (((l i * (f i (y : Fin n → ℝ)).toReal : ℝ) : EReal)) =
                    ((l i : EReal) * (((f i (y : Fin n → ℝ)).toReal : ℝ) : EReal)) := by
                exact EReal.coe_mul _ _
              calc
                ((l i : EReal) * f i (y : Fin n → ℝ))
                    = ((l i : EReal) * (((f i (y : Fin n → ℝ)).toReal : ℝ) : EReal)) := by
                        rw [EReal.coe_toReal hneTop hneBot]
                _ = (((l i * (f i (y : Fin n → ℝ)).toReal : ℝ) : EReal)) := by
                      symm
                      exact hterm
        _ = (((∑ i : Fin m, l i * (f i (y : Fin n → ℝ)).toReal) : ℝ) : EReal) := by
              symm
              exact EReal.coe_finsetSum Finset.univ (fun i : Fin m => l i * (f i (y : Fin n → ℝ)).toReal)
    rw [hEqCoe]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hriLower :
      ∀ y ∈ euclideanRelativeInterior n D,
        g (y : Fin n → ℝ) ≥ ((0 : ℝ) : EReal) := by
    intro y hyri
    have hxriFin : (y : Fin n → ℝ) ∈ euclideanRelativeInterior_fin n C :=
      (mem_euclideanRelativeInterior_fin_iff (n := n) (C := C) (x := (y : Fin n → ℝ))).2
        (by simpa [D] using hyri)
    simpa [g] using hriE (y : Fin n → ℝ) hxriFin
  have hclLower :
      ∀ y ∈ closure (euclideanRelativeInterior n D),
        g (y : Fin n → ℝ) ≥ ((0 : ℝ) : EReal) :=
    convexFunction_ge_on_closure_of_convexSet (n := n) (f := g) hg
      (C := euclideanRelativeInterior n D) hriConv hriFinite (α := 0) hriLower
  have hD_to_hriClosure : closure D ⊆ closure (euclideanRelativeInterior n D) :=
    euclidean_closure_subset_closure_relativeInterior_of_nonempty (n := n) (C := D) hDconv hDne
  intro x hxC
  -- Transport `x ∈ C` to the Euclidean model and then back to the original coordinates.
  have hxD : (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x ∈ D := ⟨x, hxC, rfl⟩
  have hxClosureD : (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x ∈ closure D :=
    subset_closure hxD
  have hxClosureRi :
      (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x ∈ closure (euclideanRelativeInterior n D) :=
    hD_to_hriClosure hxClosureD
  have hxLower :
      g (((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) ≥
        ((0 : ℝ) : EReal) :=
    hclLower ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm x) hxClosureRi
  simpa [g] using hxLower

/-- Let `C` be convex and let `f₁, …, fₘ` be a nonempty family of proper convex functions with
`dom fᵢ ⊇ ri C`. Exactly one alternative holds:
(a) there exists `x ∈ C` with `fᵢ x < 0` for all `i`;
(b) there exist nonnegative multipliers `λᵢ`, not all zero, such that
`∑ i, λᵢ fᵢ x ≥ 0` for every `x ∈ C`. -/
theorem xor_strictFeasible_nonneg_weightedSum {n m : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (hm : 0 < m)
    (f : Fin m → (Fin n → ℝ) → EReal)
    (hf : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom_ri :
      ∀ i, euclideanRelativeInterior_fin n C ⊆ effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)) :
    Xor
      (∃ x, x ∈ C ∧ ∀ i : Fin m, f i x < (0 : EReal))
      (∃ l : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ l i) ∧
          (∃ i : Fin m, l i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x)) := by
  -- Rewrite `Xor` into the disjunctive normal form used for the two-case proof.
  rw [xor_def]
  by_cases hCempty : C = ∅
  · -- Empty-set branch: strict feasibility is impossible, while a certificate is vacuous.
    right
    refine ⟨?_, ?_⟩
    · exact exists_certificate_of_eq_empty C hm f hCempty
    · rintro ⟨x, hxC, _⟩
      simp [hCempty] at hxC
  · -- In the nonempty case, separate the upper image and extend the bound to the boundary.
    by_cases hStrictC : (∃ x, x ∈ C ∧ ∀ i : Fin m, f i x < (0 : EReal))
    · left
      refine ⟨hStrictC, ?_⟩
      -- Any global nonnegative multiplier certificate would contradict this strict point.
      intro hcert
      exact (not_strictFeasible_of_weightedSum_certificate C f hcert) hStrictC
    · right
      have hNotStrictRi :
          ¬ (∃ x, x ∈ euclideanRelativeInterior_fin n C ∧ ∀ i : Fin m, f i x < (0 : EReal)) :=
        by
          rintro ⟨x, hx, hlt⟩
          rw [euclideanRelativeInterior_fin_eq_intrinsicInterior] at hx
          exact hStrictC ⟨x, intrinsicInterior_subset hx, hlt⟩
      let U : Set (Fin m → ℝ) :=
        {u : Fin m → ℝ | ∃ x ∈ euclideanRelativeInterior_fin n C, ∀ i : Fin m, (f i x).toReal ≤ u i}
      let O : Set (Fin m → ℝ) := {u : Fin m → ℝ | ∀ i : Fin m, u i < 0}
      have hO_nonempty_convex : Set.Nonempty O ∧ Convex ℝ O := by
        simpa [O] using nonempty_convex_openNegativeOrthant (Fin m)
      have hUO_disjoint : Disjoint U O := by
        simpa [U, O] using
          disjoint_upperImage_openNegativeOrthant C f hf hdom_ri hNotStrictRi
      have hUO_disjoint_intrinsic :
          Disjoint (intrinsicInterior ℝ U) (intrinsicInterior ℝ O) := by
        exact hUO_disjoint.mono intrinsicInterior_subset intrinsicInterior_subset
      have hCne : C.Nonempty := by
        by_contra hCnotne
        exact hCempty (Set.not_nonempty_iff_eq_empty.mp hCnotne)
      have hU_nonempty_convex : U.Nonempty ∧ Convex ℝ U := by
        have hri : Convex ℝ (euclideanRelativeInterior_fin n C) := by
          rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
          exact hC.intrinsicInterior
        have hri_ne : (euclideanRelativeInterior_fin n C).Nonempty := by
          rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
          exact (intrinsicInterior_nonempty hC).2 hCne
        refine ⟨?_, ?_⟩
        · obtain ⟨x, hx⟩ := hri_ne
          exact ⟨fun i => (f i x).toReal, x, hx, fun _ => le_rfl⟩
        · exact ConvexOn.convex_upperImage hri
            (fun i => (convexOn_toReal_effectiveDomain (hf i)).subset (hdom_ri i) hri)
      have hsepExists : ∃ H, HyperplaneSeparatesProperly m H U O := by
        exact (exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior
          (n := m) (C₁ := U) (C₂ := O)
          hU_nonempty_convex.1 hO_nonempty_convex.1
          hU_nonempty_convex.2 hO_nonempty_convex.2).2 hUO_disjoint_intrinsic
      rcases hsepExists with ⟨H, hHsep⟩
      have hsepOriented :
          ∃ b β, b ≠ 0 ∧
            H = {x | x ⬝ᵥ b = β} ∧
            (∀ x ∈ U, β ≤ x ⬝ᵥ b) ∧
            (∀ x ∈ O, x ⬝ᵥ b ≤ β) ∧
            ¬ (U ⊆ H ∧ O ⊆ H) := by
        exact hyperplaneSeparatesProperly_oriented m H U O hHsep
      rcases hsepOriented with ⟨b, β, hb_ne_zero, hHdef, hU_lower, hO_upper, hNotBothInH⟩
      have _hHdef : H = {x | x ⬝ᵥ b = β} := hHdef
      have _hNotBothInH : ¬ (U ⊆ H ∧ O ⊆ H) := hNotBothInH
      -- Extract the real-valued certificate on `ri C` from the oriented separator.
      have hriRealCert :
          ∃ l : Fin m → ℝ,
            (∀ i : Fin m, 0 ≤ l i) ∧
              (∃ i : Fin m, l i ≠ 0) ∧
                (∀ x ∈ euclideanRelativeInterior_fin n C,
                  0 ≤ ∑ i : Fin m, l i * (f i x).toReal) := by
        exact exists_real_certificate_of_separator C f U O rfl rfl b β
          hb_ne_zero hU_lower hO_upper
      rcases hriRealCert with ⟨l, hl_nonneg, hl_nontriv, hriReal⟩
      -- Convert the certificate to `EReal` on `ri C`, then promote it to all of `C`.
      have hriE :
          ∀ x ∈ euclideanRelativeInterior_fin n C,
            (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x :=
        weightedSum_nonneg_of_toReal_on (euclideanRelativeInterior_fin n C) f hf hdom_ri l
          hriReal
      have hglobal :
          ∀ x, x ∈ C → (0 : EReal) ≤ ∑ i : Fin m, ((l i : ℝ) : EReal) * f i x := by
        intro x hxC
        exact weightedSum_nonneg_on_of_on_relativeInterior C hC hCne f hf hdom_ri l
          hl_nonneg hriE x hxC
      exact ⟨⟨l, hl_nonneg, hl_nontriv, hglobal⟩, hStrictC⟩

/-- A nonnegative weighted-sum certificate with a positive multiplier in the strict block
excludes a common point satisfying the strict and weak inequalities on `C`. -/
theorem not_mixedFeasible_of_weightedSum_certificate {X : Type*} {k l : ℕ}
    (C : Set X)
    (fStrict : Fin k → X → EReal)
    (fAffine : Fin l → X → ℝ)
    (hPrimal :
      ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ 0))
    (hDual :
      ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
        (∀ i : Fin k, 0 ≤ lamStrict i) ∧
          (∀ j : Fin l, 0 ≤ lamAffine j) ∧
            (∃ i : Fin k, lamStrict i ≠ 0) ∧
              (∀ x, x ∈ C →
                (0 : EReal) ≤
                  (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                    ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal))) :
    False := by
  rcases hPrimal with ⟨x, hxC, hxStrict, hxAffine⟩
  rcases hDual with
    ⟨lamStrict, lamAffine, hlamStrict_nonneg, hlamAffine_nonneg, hstrict_nonzero, hglobal⟩
  rcases hstrict_nonzero with ⟨i0, hi0ne⟩
  have hi0pos : 0 < lamStrict i0 :=
    lt_of_le_of_ne (hlamStrict_nonneg i0) (by simpa [eq_comm] using hi0ne)
  -- Show one strict-block summand is strictly negative.
  have hterm_i0_lt :
      ((lamStrict i0 : ℝ) : EReal) * fStrict i0 x < (0 : EReal) := by
    have hfi0neg : fStrict i0 x < (0 : EReal) := hxStrict i0
    rcases (EReal.exists (p := fun z : EReal => z = fStrict i0 x)).1 (by
      exact ⟨fStrict i0 x, rfl⟩) with hbot | htop | hcoe
    · have hfi0bot : fStrict i0 x = (⊥ : EReal) := by simpa [eq_comm] using hbot
      have hmulBot : ((lamStrict i0 : ℝ) : EReal) * (⊥ : EReal) = (⊥ : EReal) := by
        simpa using (EReal.coe_mul_bot_of_pos hi0pos)
      have hmul : ((lamStrict i0 : ℝ) : EReal) * fStrict i0 x = (⊥ : EReal) := by
        simpa [hfi0bot] using hmulBot
      simp [hmul]
    · exfalso
      have hfi0top : fStrict i0 x = (⊤ : EReal) := by simpa [eq_comm] using htop
      have : ¬ ((⊤ : EReal) < (0 : EReal)) := by simp
      exact this (by simp [hfi0top] at hfi0neg)
    · rcases hcoe with ⟨r, hr⟩
      have hrneg : r < 0 := by
        have : ((r : ℝ) : EReal) < (0 : EReal) := by simpa [hr] using hfi0neg
        exact (EReal.coe_lt_coe_iff).1 this
      have hmulR : lamStrict i0 * r < 0 := mul_neg_of_pos_of_neg hi0pos hrneg
      have hmulE : (((lamStrict i0 * r : ℝ) : EReal) < (0 : EReal)) := by
        exact_mod_cast hmulR
      simpa [hr, EReal.coe_mul] using hmulE
  let termStrict : Fin k → EReal := fun i => ((lamStrict i : ℝ) : EReal) * fStrict i x
  let termAffine : Fin l → EReal := fun j => ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)
  -- Every strict-block summand is nonpositive at the primal point.
  have htermStrict_nonpos : ∀ i : Fin k, termStrict i ≤ 0 := by
    intro i
    exact mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast hlamStrict_nonneg i) (hxStrict i).le
  have hstrict_erase_nonpos : Finset.sum (Finset.univ.erase i0) termStrict ≤ 0 := by
    refine Finset.sum_nonpos ?_
    intro i hi
    exact htermStrict_nonpos i
  have hstrict_sum_le_i0 : Finset.sum Finset.univ termStrict ≤ termStrict i0 := by
    have hsplit :
        termStrict i0 + Finset.sum (Finset.univ.erase i0) termStrict =
          Finset.sum Finset.univ termStrict := by
      simpa [termStrict, add_comm, add_left_comm, add_assoc] using
        (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin k))) (a := i0) (f := termStrict)
          (by simp))
    have haux :
        termStrict i0 + Finset.sum (Finset.univ.erase i0) termStrict ≤ termStrict i0 + 0 :=
      add_le_add_right hstrict_erase_nonpos (termStrict i0)
    calc
      Finset.sum Finset.univ termStrict =
          termStrict i0 + Finset.sum (Finset.univ.erase i0) termStrict := by
          exact hsplit.symm
      _ ≤ termStrict i0 + 0 := haux
      _ = termStrict i0 := by simp
  have hstrict_sum_lt_zero : Finset.sum Finset.univ termStrict < (0 : EReal) :=
    lt_of_le_of_lt hstrict_sum_le_i0 (by simpa [termStrict] using hterm_i0_lt)
  -- Every affine-block summand is nonpositive at the primal point.
  have htermAffine_nonpos : ∀ j : Fin l, termAffine j ≤ 0 := by
    intro j
    have hAffine_nonpos : ((fAffine j x : ℝ) : EReal) ≤ (0 : EReal) := by
      exact_mod_cast (hxAffine j)
    exact mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast hlamAffine_nonneg j) hAffine_nonpos
  have haffine_sum_nonpos : Finset.sum Finset.univ termAffine ≤ (0 : EReal) := by
    refine Finset.sum_nonpos ?_
    intro j hj
    exact htermAffine_nonpos j
  have htotal_lt_zero :
      (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
          ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) < (0 : EReal) := by
    have hsum_lt :
        Finset.sum Finset.univ termStrict + Finset.sum Finset.univ termAffine < (0 : EReal) := by
      let strictSum : EReal := Finset.sum Finset.univ termStrict
      let affineSum : EReal := Finset.sum Finset.univ termAffine
      have hsum_le_strict :
          strictSum + affineSum ≤ strictSum := by
        have haux : strictSum + affineSum ≤ strictSum + (0 : EReal) := by
          exact add_le_add_right haffine_sum_nonpos strictSum
        simpa using haux
      have hstrict_sum_lt_zero' : strictSum < (0 : EReal) := by
        simpa [strictSum] using hstrict_sum_lt_zero
      have hsum_lt' : strictSum + affineSum < (0 : EReal) :=
        lt_of_le_of_lt hsum_le_strict hstrict_sum_lt_zero'
      simpa [strictSum, affineSum] using hsum_lt'
    simpa [termStrict, termAffine] using hsum_lt
  -- Contradict the dual global nonnegativity inequality at the primal witness.
  exact (not_lt_of_ge (hglobal x hxC)) htotal_lt_zero

/-- For a strict extended-real convex block and a real convex block shifted by `ε`,
exactly one of joint strict feasibility on `C` and a globally nonnegative weighted sum
with nonnegative, jointly nonzero multipliers holds. The strict components are proper
on the whole space and finite on the relative interior of `C`. -/
theorem xor_strictFeasible_lt_shift_weightedSum {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (hklPos : 0 < k + l)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fWeak : Fin l → (Fin n → ℝ) → ℝ)
    (hfWeak : ∀ j : Fin l, ConvexOn ℝ Set.univ (fWeak j))
    (ε : ℝ) :
    Xor
      (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fWeak j x < ε))
      (∃ lamStrict : Fin k → ℝ, ∃ lamWeak : Fin l → ℝ,
        (∀ i : Fin k, 0 ≤ lamStrict i) ∧
          (∀ j : Fin l, 0 ≤ lamWeak j) ∧
            ((∃ i : Fin k, lamStrict i ≠ 0) ∨ (∃ j : Fin l, lamWeak j ≠ 0)) ∧
              (∀ x, x ∈ C →
                (0 : EReal) ≤
                  (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                    ∑ j : Fin l, ((lamWeak j : ℝ) : EReal) * (((fWeak j x - ε : ℝ) : EReal)))) := by
  let fShift : Fin (k + l) → (Fin n → ℝ) → EReal :=
    Fin.append fStrict (fun j x => ((fWeak j x - ε : ℝ) : EReal))
  -- Build proper convexity for each appended component.
  have hfShift :
      ∀ q : Fin (k + l),
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fShift q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fShift] using hfStrict i
    · intro j
      have hconv : ConvexOn ℝ Set.univ (fun x => fWeak j x - ε) := by
        have heq : (fun x => fWeak j x - ε) = fWeak j + (fun _ => -ε) := by
          funext x
          exact sub_eq_add_neg _ _
        rw [heq]
        exact (hfWeak j).add_const (-ε)
      have hproper : ProperConvexFunctionOn Set.univ
          (fun x => ((fWeak j x - ε : ℝ) : EReal)) := by
        refine ⟨convexFunctionOn_of_convexOn_real hconv, ?_, ?_⟩
        · exact ⟨(0, fWeak j 0 - ε), mem_epigraph_univ_iff.mpr le_rfl⟩
        · intro x _
          exact EReal.coe_ne_bot _
      simpa [fShift] using hproper
  -- Build `ri C ⊆ dom` for each appended component.
  have hdomShift :
      ∀ q : Fin (k + l),
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fShift q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fShift] using hdomStrict i
    · intro j
      rw [show fShift (Fin.natAdd k j) = (fun x => ((fWeak j x - ε : ℝ) : EReal)) by
        simp [fShift], effectiveDomain_univ_coe_real]
      exact Set.subset_univ _
  have hAlt :=
    ConvexInequality.xor_strictFeasible_nonneg_weightedSum C hC hklPos fShift hfShift hdomShift
  -- Rewrite `Xor` and translate both branches to strict/affine coordinates.
  rw [xor_def] at hAlt ⊢
  rcases hAlt with hAlt | hAlt
  · left
    rcases hAlt with ⟨hxShift, hxNoDual⟩
    refine ⟨?_, ?_⟩
    · rcases hxShift with ⟨x, hxC, hxShiftAll⟩
      refine ⟨x, hxC, ?_, ?_⟩
      · intro i
        simpa [fShift] using hxShiftAll (Fin.castAdd l i)
      · intro j
        have hshift : ((fWeak j x - ε : ℝ) : EReal) < (0 : EReal) := by
          simpa [fShift] using hxShiftAll (Fin.natAdd k j)
        have hreal : fWeak j x - ε < 0 := (EReal.coe_lt_coe_iff).1 hshift
        linarith
    · intro hDual
      apply hxNoDual
      rcases hDual with ⟨lamStrict, lamWeak, hlamStrict, hlamWeak, hnontriv, hglobal⟩
      refine ⟨Fin.append lamStrict lamWeak, ?_, ?_, ?_⟩
      · intro q
        refine Fin.addCases ?_ ?_ q
        · intro i
          simpa using hlamStrict i
        · intro j
          simpa using hlamWeak j
      · by_contra hzero
        have hstrictZero : ∀ i : Fin k, lamStrict i = 0 := by
          intro i
          by_contra hi
          have hcastNe : Fin.append lamStrict lamWeak (Fin.castAdd l i) ≠ 0 := by
            simpa using hi
          have hcastEx : ∃ q : Fin (k + l), Fin.append lamStrict lamWeak q ≠ 0 :=
            ⟨Fin.castAdd l i, hcastNe⟩
          exact hzero hcastEx
        have haffineZero : ∀ j : Fin l, lamWeak j = 0 := by
          intro j
          by_contra hj
          have hnatNe : Fin.append lamStrict lamWeak (Fin.natAdd k j) ≠ 0 := by
            simpa using hj
          have hnatEx : ∃ q : Fin (k + l), Fin.append lamStrict lamWeak q ≠ 0 :=
            ⟨Fin.natAdd k j, hnatNe⟩
          exact hzero hnatEx
        rcases hnontriv with hstrictNonzero | haffineNonzero
        · rcases hstrictNonzero with ⟨i, hi⟩
          exact hi (hstrictZero i)
        · rcases haffineNonzero with ⟨j, hj⟩
          exact hj (haffineZero j)
      · intro x hxC
        simpa [fShift, Fin.sum_univ_add] using hglobal x hxC
  · right
    rcases hAlt with ⟨hDualShift, hNoShift⟩
    refine ⟨?_, ?_⟩
    · rcases hDualShift with ⟨w, hw_nonneg, hw_nontriv, hglobal⟩
      refine ⟨(fun i => w (Fin.castAdd l i)), (fun j => w (Fin.natAdd k j)), ?_, ?_, ?_, ?_⟩
      · intro i
        exact hw_nonneg (Fin.castAdd l i)
      · intro j
        exact hw_nonneg (Fin.natAdd k j)
      · by_contra hnone
        have hstrictZero : ∀ i : Fin k, w (Fin.castAdd l i) = 0 := by
          intro i
          by_contra hi
          exact hnone (Or.inl ⟨i, hi⟩)
        have haffineZero : ∀ j : Fin l, w (Fin.natAdd k j) = 0 := by
          intro j
          by_contra hj
          exact hnone (Or.inr ⟨j, hj⟩)
        have hallZero : ∀ q : Fin (k + l), w q = 0 :=
          (Fin.forall_fin_add (P := fun q : Fin (k + l) => w q = 0)).2
            ⟨hstrictZero, haffineZero⟩
        rcases hw_nontriv with ⟨q, hq⟩
        exact hq (hallZero q)
      · intro x hxC
        simpa [Fin.sum_univ_add, fShift] using hglobal x hxC
    · intro hx
      apply hNoShift
      rcases hx with ⟨x, hxC, hxStrict, hxAffine⟩
      refine ⟨x, hxC, ?_⟩
      intro q
      refine Fin.addCases ?_ ?_ q
      · intro i
        simpa [fShift] using hxStrict i
      · intro j
        have hreal : fWeak j x < ε := hxAffine j
        have hE : (((fWeak j x - ε : ℝ) : EReal) < (0 : EReal)) := by
          exact_mod_cast (sub_lt_zero.mpr hreal)
        simpa [fShift] using hE

/-- If the weak block is feasible on `C`, a certificate for its positive shift gives a
certificate for the unshifted block with a nonzero strict multiplier. -/
theorem strictCertificate_of_shiftedCertificate {X : Type*} {k l : ℕ}
    (C : Set X)
    (fStrict : Fin k → X → EReal)
    (fAffine : Fin l → X → ℝ)
    (hFeas : ∃ x, x ∈ C ∧ ∀ j : Fin l, fAffine j x ≤ 0)
    (ε : ℝ) (hε : 0 < ε)
    (hShiftedDual :
      ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
        (∀ i : Fin k, 0 ≤ lamStrict i) ∧
          (∀ j : Fin l, 0 ≤ lamAffine j) ∧
            ((∃ i : Fin k, lamStrict i ≠ 0) ∨ (∃ j : Fin l, lamAffine j ≠ 0)) ∧
              (∀ x, x ∈ C →
                (0 : EReal) ≤
                  (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                    ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * (((fAffine j x - ε : ℝ) : EReal)))) :
    ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
      (∀ i : Fin k, 0 ≤ lamStrict i) ∧
        (∀ j : Fin l, 0 ≤ lamAffine j) ∧
          (∃ i : Fin k, lamStrict i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤
                (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                  ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
  rcases hShiftedDual with
    ⟨lamStrict, lamAffine, hlamStrict_nonneg, hlamAffine_nonneg, hnontriv, hglobalShifted⟩
  -- Exclude the degenerate case `lamStrict = 0` by evaluating the shifted inequality at
  -- a weak-feasible point of `C`.
  have hstrict_nonzero : ∃ i : Fin k, lamStrict i ≠ 0 := by
    by_contra hno
    have hstrictZero : ∀ i : Fin k, lamStrict i = 0 := by
      intro i
      by_contra hi
      exact hno ⟨i, hi⟩
    have haffine_nonzero : ∃ j : Fin l, lamAffine j ≠ 0 := by
      rcases hnontriv with hstrict | haffine
      · exact False.elim (hno hstrict)
      · exact haffine
    rcases hFeas with ⟨x0, hx0C, hx0Affine⟩
    rcases haffine_nonzero with ⟨j0, hj0ne⟩
    have hj0ne' : 0 ≠ lamAffine j0 := by
      simpa [eq_comm] using hj0ne
    have hj0pos : 0 < lamAffine j0 :=
      lt_of_le_of_ne (hlamAffine_nonneg j0) hj0ne'
    have hshift_j0_neg : fAffine j0 x0 - ε < 0 := by
      linarith [hx0Affine j0, hε]
    let termAffine : Fin l → EReal :=
      fun j => ((lamAffine j : ℝ) : EReal) * (((fAffine j x0 - ε : ℝ) : EReal))
    have hterm_j0_lt : termAffine j0 < (0 : EReal) := by
      have hmulR : lamAffine j0 * (fAffine j0 x0 - ε) < 0 :=
        mul_neg_of_pos_of_neg hj0pos hshift_j0_neg
      have hmulE : (((lamAffine j0 * (fAffine j0 x0 - ε) : ℝ) : EReal) < (0 : EReal)) := by
        exact_mod_cast hmulR
      simpa [termAffine, EReal.coe_mul] using hmulE
    have htermAffine_nonpos : ∀ j : Fin l, termAffine j ≤ 0 := by
      intro j
      have hshift_nonpos : fAffine j x0 - ε ≤ 0 := by
        linarith [hx0Affine j, hε]
      have hshift_nonposE : (((fAffine j x0 - ε : ℝ) : EReal) ≤ (0 : EReal)) := by
        exact_mod_cast hshift_nonpos
      have hlamE : (0 : EReal) ≤ ((lamAffine j : ℝ) : EReal) := by
        exact_mod_cast (hlamAffine_nonneg j)
      exact mul_nonpos_of_nonneg_of_nonpos hlamE hshift_nonposE
    have hsum_erase_nonpos : Finset.sum (Finset.univ.erase j0) termAffine ≤ 0 := by
      refine Finset.sum_nonpos ?_
      intro j hj
      exact htermAffine_nonpos j
    have hsum_le_j0 : Finset.sum Finset.univ termAffine ≤ termAffine j0 := by
      have hsplit : termAffine j0 + Finset.sum (Finset.univ.erase j0) termAffine =
          Finset.sum Finset.univ termAffine := by
        simpa [termAffine, add_comm, add_left_comm, add_assoc] using
          (Finset.sum_erase_add (s := (Finset.univ : Finset (Fin l))) (a := j0) (f := termAffine)
            (by simp))
      have haux :
          termAffine j0 + Finset.sum (Finset.univ.erase j0) termAffine ≤ termAffine j0 + 0 :=
        add_le_add_right hsum_erase_nonpos (termAffine j0)
      calc
        Finset.sum Finset.univ termAffine =
            termAffine j0 + Finset.sum (Finset.univ.erase j0) termAffine := by
              exact hsplit.symm
        _ ≤ termAffine j0 + 0 := haux
        _ = termAffine j0 := by simp
    have haffine_sum_lt_zero : Finset.sum Finset.univ termAffine < (0 : EReal) :=
      lt_of_le_of_lt hsum_le_j0 hterm_j0_lt
    have hstrict_sum_zero :
        (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x0) = (0 : EReal) := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp [hstrictZero i]
    have htotal_lt_zero :
        (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x0) +
            ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * (((fAffine j x0 - ε : ℝ) : EReal))
              < (0 : EReal) := by
      simpa [hstrict_sum_zero, termAffine] using haffine_sum_lt_zero
    exact (not_lt_of_ge (hglobalShifted x0 hx0C)) htotal_lt_zero
  -- Drop the negative shift `-ε` term to obtain the target inequality on all `x ∈ C`.
  refine ⟨lamStrict, lamAffine, hlamStrict_nonneg, hlamAffine_nonneg, hstrict_nonzero, ?_⟩
  intro x hxC
  have hshifted := hglobalShifted x hxC
  let strictSum : EReal := ∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x
  have hsum_shifted_le_target :
      (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * (((fAffine j x - ε : ℝ) : EReal))) ≤
        (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    have hbase : (((fAffine j x - ε : ℝ) : EReal) ≤ ((fAffine j x : ℝ) : EReal)) := by
      exact_mod_cast (sub_le_self (fAffine j x) (le_of_lt hε))
    have hlamE : (0 : EReal) ≤ ((lamAffine j : ℝ) : EReal) := by
      exact_mod_cast (hlamAffine_nonneg j)
    exact mul_le_mul_of_nonneg_left hbase hlamE
  have hsum_shifted_le_target_full :
      strictSum + (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * (((fAffine j x - ε : ℝ) : EReal)))
        ≤ strictSum + (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      add_le_add_left hsum_shifted_le_target strictSum
  have hshifted' :
      (0 : EReal) ≤
        strictSum + (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * (((fAffine j x - ε : ℝ) : EReal))) := by
    simpa [strictSum] using hshifted
  have htarget' :
      (0 : EReal) ≤
        strictSum + (∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) :=
    le_trans hshifted' hsum_shifted_le_target_full
  simpa [strictSum] using htarget'

/-- If a weighted sum of affine functions is nonnegative on the strictly feasible
points of a convex set `C`, its affine map can be appended to the strict family.
When the strict functions are proper convex and their domains contain `ri C`,
the augmented family has a global nonnegative weighted sum on `C` with
nonnegative multipliers that are jointly nonzero. -/
theorem exists_augmentedCertificate_of_affineSupport
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g)
    (lamAffineSupport : Fin l → ℝ)
    (hSupportOnStrictFeasible :
      ∀ x, x ∈ C → (∀ i : Fin k, fStrict i x < (0 : EReal)) →
        0 ≤ ∑ j : Fin l, lamAffineSupport j * fAffine j x) :
    ∃ gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      (∀ x : Fin n → ℝ, gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x) ∧
        ∃ muStrict : Fin k → ℝ, ∃ mu0 : ℝ,
          (∀ i : Fin k, 0 ≤ muStrict i) ∧
            0 ≤ mu0 ∧
              ((∃ i : Fin k, muStrict i ≠ 0) ∨ mu0 ≠ 0) ∧
                (∀ x, x ∈ C →
                  (0 : EReal) ≤
                    (∑ i : Fin k, ((muStrict i : ℝ) : EReal) * fStrict i x) +
                      ((mu0 : ℝ) : EReal) * ((gSupport x : ℝ) : EReal)) := by
  classical
  choose gAffine hgAffine using hAffine
  let gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ := ∑ j : Fin l, lamAffineSupport j • gAffine j
  have hgSupport (x : Fin n → ℝ) : gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x := by
    dsimp only [gSupport]
    rw [AffineMap.sum_smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun f : (Fin n → ℝ) → ℝ =>
      lamAffineSupport j * f x) (hgAffine j).symm
  have hproperSupport := gSupport.properConvexFunctionOn_coe
  have hdomSupport :
      euclideanRelativeInterior_fin n C ⊆
        effectiveDomain Set.univ (fun x => (gSupport x : EReal)) := by
    rw [effectiveDomain_univ_coe_real]
    exact Set.subset_univ _
  let fAug : Fin (k + 1) → (Fin n → ℝ) → EReal :=
    Fin.append fStrict (fun _ x => ((gSupport x : ℝ) : EReal))
  have hfAug :
      ∀ q : Fin (k + 1),
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fAug q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fAug] using hfStrict i
    · intro j
      have hj0 : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj0
      simpa [fAug] using hproperSupport
  have hdomAug :
      ∀ q : Fin (k + 1),
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fAug q) := by
    intro q
    refine Fin.addCases ?_ ?_ q
    · intro i
      simpa [fAug] using hdomStrict i
    · intro j
      have hj0 : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj0
      simpa [fAug] using hdomSupport
  have hNoAugPrimal :
      ¬ (∃ x, x ∈ C ∧ (∀ q : Fin (k + 1), fAug q x < (0 : EReal))) := by
    intro hAugPrimal
    rcases hAugPrimal with ⟨x, hxC, hxAugAll⟩
    have hxStrict : ∀ i : Fin k, fStrict i x < (0 : EReal) := by
      intro i
      simpa [fAug] using hxAugAll (Fin.castAdd 1 i)
    have hSupportNonneg : 0 ≤ ∑ j : Fin l, lamAffineSupport j * fAffine j x :=
      hSupportOnStrictFeasible x hxC hxStrict
    have hxAugLast : ((gSupport x : ℝ) : EReal) < (0 : EReal) := by
      simpa [fAug] using hxAugAll (Fin.natAdd k (0 : Fin 1))
    have hxSupportNeg : gSupport x < 0 := (EReal.coe_lt_coe_iff).1 hxAugLast
    have hxSupportNonnegReal : 0 ≤ gSupport x := by
      simpa [hgSupport x] using hSupportNonneg
    exact (not_lt_of_ge hxSupportNonnegReal) hxSupportNeg
  have hAlt :=
    xor_strictFeasible_nonneg_weightedSum C hC (Nat.succ_pos k) fAug hfAug hdomAug
  rw [xor_def] at hAlt
  rcases hAlt with hAugPrimalOrNoDual | hAugDualOrNoPrimal
  · rcases hAugPrimalOrNoDual with ⟨hAugPrimal, _hNoDual⟩
    exact False.elim (hNoAugPrimal hAugPrimal)
  · rcases hAugDualOrNoPrimal with ⟨hAugDual, _hNoPrimal⟩
    rcases hAugDual with ⟨w, hw_nonneg, hw_nontriv, hglobal⟩
    have hw_split_nontriv :
        (∃ i : Fin k, w (Fin.castAdd 1 i) ≠ 0) ∨ w (Fin.natAdd k (0 : Fin 1)) ≠ 0 := by
      rcases hw_nontriv with ⟨q, hq⟩
      by_cases hqk : (q : ℕ) < k
      · let i : Fin k := ⟨(q : ℕ), hqk⟩
        have hqeq : q = Fin.castAdd 1 i := by
          apply Fin.ext
          rfl
        exact Or.inl ⟨i, by simpa [hqeq] using hq⟩
      · have hqge : k ≤ (q : ℕ) := Nat.le_of_not_lt hqk
        have hqle : (q : ℕ) ≤ k := Nat.le_of_lt_succ q.is_lt
        have hqeqNat : (q : ℕ) = k := le_antisymm hqle hqge
        have hqeq : q = Fin.natAdd k (0 : Fin 1) := by
          apply Fin.ext
          simp [hqeqNat]
        exact Or.inr (by simpa [hqeq] using hq)
    refine ⟨gSupport, hgSupport, ?_⟩
    refine ⟨(fun i => w (Fin.castAdd 1 i)), w (Fin.natAdd k (0 : Fin 1)), ?_, ?_, ?_, ?_⟩
    · intro i
      exact hw_nonneg (Fin.castAdd 1 i)
    · exact hw_nonneg (Fin.natAdd k (0 : Fin 1))
    · rcases hw_split_nontriv with hstrict | hlast
      · exact Or.inl hstrict
      · exact Or.inr hlast
    · intro x hxC
      -- Expand the appended sum into strict and support-weighted components.
      simpa [fAug, Fin.sum_univ_add] using hglobal x hxC

/-- An affine support function that is nonnegative on `C` and is a
weighted sum with nonnegative weights gives a nonnegative weighted sum at every
point of the joint upper image of the strict-feasible subset of `C`. -/
theorem affineSupport_nonneg_on_strictUpperImage
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (U : Set (Fin l → ℝ))
    (hU_def :
      U = {u : Fin l → ℝ |
        ∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧ (∀ j : Fin l, fAffine j x ≤ u j)})
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hgSupport : ∀ x : Fin n → ℝ, gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hSupport_nonneg_on_C : ∀ x, x ∈ C → 0 ≤ gSupport x) :
    ∀ u, u ∈ U → 0 ≤ ∑ j : Fin l, lamAffineSupport j * u j := by
  let S : Set (Fin n → ℝ) := {x ∈ C | ∀ i : Fin k, fStrict i x < (0 : EReal)}
  have hU : U = upperImage S fAffine := by
    ext u
    rw [hU_def, upperImage.mem_iff]
    change (∃ x, x ∈ C ∧ (∀ i : Fin k, fStrict i x < (0 : EReal)) ∧
      (∀ j : Fin l, fAffine j x ≤ u j)) ↔
      ∃ x, (x ∈ C ∧ ∀ i : Fin k, fStrict i x < (0 : EReal)) ∧
        (∀ j : Fin l, fAffine j x ≤ u j)
    simp only [and_assoc]
  have hS : ∀ x ∈ S, 0 ≤ ∑ j : Fin l, lamAffineSupport j * fAffine j x := by
    rintro x ⟨hxC, _⟩
    rw [← hgSupport x]
    exact hSupport_nonneg_on_C x hxC
  intro u hu
  rw [hU] at hu
  exact upperImage.weightedSum_nonneg S fAffine lamAffineSupport hlamAffineSupport_nonneg hS hu

/-- Suppose a nonnegative weighted sum of affine functions
on the strict-feasible subset of `C` supplies an augmented certificate, and
every augmented certificate with zero strict multipliers is ruled out.
Then there are nonnegative multipliers for the strict and unshifted affine
functions giving a nonnegative extended-real sum on `C`, with at least one
strict multiplier nonzero. -/
theorem strictCertificate_of_affineSupport
    {n k l : ℕ}
    (C : Set (Fin n → ℝ))
    (hC : Convex ℝ C)
    (fStrict : Fin k → (Fin n → ℝ) → EReal)
    (hfStrict : ∀ i : Fin k,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (hdomStrict :
      ∀ i : Fin k,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i))
    (fAffine : Fin l → (Fin n → ℝ) → ℝ)
    (hAffine : ∀ j : Fin l, ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g)
    (lamAffineSupport : Fin l → ℝ)
    (hlamAffineSupport_nonneg : ∀ j : Fin l, 0 ≤ lamAffineSupport j)
    (hSupportOnStrictFeasible :
      ∀ x, x ∈ C → (∀ i : Fin k, fStrict i x < (0 : EReal)) →
        0 ≤ ∑ j : Fin l, lamAffineSupport j * fAffine j x)
    (hAffineOnlyContradiction :
      ∀ (gSupport : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
        (_hgSupport : ∀ x : Fin n → ℝ,
          gSupport x = ∑ j : Fin l, lamAffineSupport j * fAffine j x)
        (muStrict : Fin k → ℝ)
        (mu0 : ℝ)
        (_hmuStrict_nonneg : ∀ i : Fin k, 0 ≤ muStrict i)
        (_hmu0_nonneg : 0 ≤ mu0)
        (_hmu_global :
          ∀ x, x ∈ C →
            (0 : EReal) ≤
              (∑ i : Fin k, ((muStrict i : ℝ) : EReal) * fStrict i x) +
                ((mu0 : ℝ) : EReal) * ((gSupport x : ℝ) : EReal))
        (_hmu_nontriv : ((∃ i : Fin k, muStrict i ≠ 0) ∨ mu0 ≠ 0)),
        muStrict = 0 → False) :
    ∃ lamStrict : Fin k → ℝ, ∃ lamAffine : Fin l → ℝ,
      (∀ i : Fin k, 0 ≤ lamStrict i) ∧
        (∀ j : Fin l, 0 ≤ lamAffine j) ∧
          (∃ i : Fin k, lamStrict i ≠ 0) ∧
            (∀ x, x ∈ C →
              (0 : EReal) ≤
                (∑ i : Fin k, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                  ∑ j : Fin l, ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
  rcases exists_augmentedCertificate_of_affineSupport
      C hC fStrict hfStrict hdomStrict fAffine hAffine lamAffineSupport
      hSupportOnStrictFeasible with
    ⟨gSupport, hgSupport, muStrict, mu0, hmuStrict_nonneg, hmu0_nonneg, hmu_nontriv, hmu_global⟩
  have hmuStrict_nonzero : ∃ i : Fin k, muStrict i ≠ 0 := by
    by_contra hNoStrict
    have hzero : muStrict = 0 := by
      funext i
      by_contra hi
      exact hNoStrict ⟨i, hi⟩
    exact hAffineOnlyContradiction gSupport hgSupport muStrict mu0
      hmuStrict_nonneg hmu0_nonneg hmu_global hmu_nontriv hzero
  refine ⟨muStrict, (fun j : Fin l => mu0 * lamAffineSupport j), hmuStrict_nonneg, ?_, hmuStrict_nonzero, ?_⟩
  · intro j
    exact mul_nonneg hmu0_nonneg (hlamAffineSupport_nonneg j)
  · intro x hxC
    -- Rewrite the support term so the augmented inequality matches target dual form.
    have haug := hmu_global x hxC
    have hsum_real :
        mu0 * gSupport x = ∑ j : Fin l, (mu0 * lamAffineSupport j) * fAffine j x := by
      calc
        mu0 * gSupport x = mu0 * (∑ j : Fin l, lamAffineSupport j * fAffine j x) := by
          rw [hgSupport x]
        _ = ∑ j : Fin l, mu0 * (lamAffineSupport j * fAffine j x) := by
          simpa using
            (Finset.mul_sum (s := (Finset.univ : Finset (Fin l)))
              (f := fun j : Fin l => lamAffineSupport j * fAffine j x) (a := mu0))
        _ = ∑ j : Fin l, (mu0 * lamAffineSupport j) * fAffine j x := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    have hscaledSupport :
        ((mu0 : ℝ) : EReal) * ((gSupport x : ℝ) : EReal) =
          ∑ j : Fin l, (((mu0 * lamAffineSupport j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
      calc
        ((mu0 : ℝ) : EReal) * ((gSupport x : ℝ) : EReal)
            = (((mu0 * gSupport x : ℝ) : EReal)) := by simp [EReal.coe_mul]
        _ = (((∑ j : Fin l, (mu0 * lamAffineSupport j) * fAffine j x : ℝ) : ℝ) : EReal) := by
              rw [hsum_real]
        _ = ∑ j : Fin l, (((mu0 * lamAffineSupport j) * fAffine j x : ℝ) : EReal) := by
              exact EReal.coe_finsetSum Finset.univ
                (fun j : Fin l => (mu0 * lamAffineSupport j) * fAffine j x)
        _ = ∑ j : Fin l, (((mu0 * lamAffineSupport j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [EReal.coe_mul, mul_assoc]
    have htarget :
        (0 : EReal) ≤
          (∑ i : Fin k, ((muStrict i : ℝ) : EReal) * fStrict i x) +
            ∑ j : Fin l, (((mu0 * lamAffineSupport j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
      calc
        (0 : EReal) ≤
            (∑ i : Fin k, ((muStrict i : ℝ) : EReal) * fStrict i x) +
              ((mu0 : ℝ) : EReal) * ((gSupport x : ℝ) : EReal) := haug
        _ =
            (∑ i : Fin k, ((muStrict i : ℝ) : EReal) * fStrict i x) +
              ∑ j : Fin l, (((mu0 * lamAffineSupport j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) := by
              rw [hscaledSupport]
    simpa using htarget

end ConvexInequality
