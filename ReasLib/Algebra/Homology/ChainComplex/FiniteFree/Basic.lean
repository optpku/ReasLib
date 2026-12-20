/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Exact
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded complexes with chosen finite free coordinates

This data owner records a bounded chain complex together with explicit finite
free coordinate models for its terms.  The coordinate data are essential for
matrix-minor invariants, so they are retained rather than hidden behind a
basis-free wrapper.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits ChainComplex

section

variable {R : Type u} [Ring R]

/-- Situation 10.102.1: a bounded chain complex of finite free `R`-modules equipped with
chosen standard-coordinate presentations. -/
@[stacks 00MS "finite free complexes"]
structure FiniteFreeComplex (R : Type u) [Ring R] (e : ℕ) where
  /-- The underlying chain complex of `R`-modules. -/
  toChainComplex : ChainComplex (ModuleCat R) ℕ
  /-- The complex is zero in degrees strictly above `e`. -/
  isZero_toChainComplex_X : ∀ i : ℕ, e < i → Limits.IsZero (toChainComplex.X i)
  /-- The ranks of the chosen standard finite free coordinate models. -/
  rank : Fin (e + 1) → ℕ
  /-- The coordinate identification of each displayed term with `Fin (rank i) → R`. -/
  termIso :
    ∀ i : Fin (e + 1),
      toChainComplex.X i ≅ ModuleCat.of R (Fin (rank i) → R)

namespace FiniteFreeComplex

variable {e : ℕ} (C : _root_.FiniteFreeComplex R e)

/-- The index of the `k`th term in the alternating tail beginning after degree `i`. -/
def alternatingRankIndex (i : Fin e) (k : Fin (e - i)) : Fin (e + 1) :=
  ⟨i.1 + 1 + k.1, by omega⟩

/-- Positions at which a bounded complex has two adjacent displayed differentials. -/
@[stacks 00MS "adjacent finite-free differential indices"]
abbrev AdjacentIndex (e : ℕ) := Fin (e - 1)

namespace AdjacentIndex

/-- The lower differential at an adjacent position. -/
@[stacks 00MS "lower adjacent differential index"]
def lower (i : AdjacentIndex e) : Fin e := ⟨i, by omega⟩

/-- The upper differential at an adjacent position. -/
@[stacks 00MS "upper adjacent differential index"]
def upper (i : AdjacentIndex e) : Fin e := ⟨i + 1, by omega⟩

/-- The common term of the two adjacent differentials. -/
@[stacks 00MS "common term of adjacent differentials"]
def term (i : AdjacentIndex e) : Fin (e + 1) := ⟨i + 1, by omega⟩

@[simp] theorem lower_val (i : AdjacentIndex e) : i.lower.val = i.val := rfl
@[simp] theorem upper_val (i : AdjacentIndex e) : i.upper.val = i.val + 1 := rfl
@[simp] theorem term_val (i : AdjacentIndex e) : i.term.val = i.val + 1 := rfl

end AdjacentIndex

/-- The standard finite free module chosen for the term indexed by `i`. -/
abbrev term (i : Fin (e + 1)) : Type u :=
  Fin (C.rank i) → R

/-- The chosen coordinate identification for the term indexed by `i`. -/
abbrev termIsoAt (i : Fin (e + 1)) :
    C.toChainComplex.X i ≅ ModuleCat.of R (C.term i) :=
  C.termIso i

/-- The differential in standard coordinates between two consecutive displayed degrees. -/
abbrev differential (i : ℕ) (hi : i < e) :
    C.term ⟨i + 1, Nat.succ_lt_succ hi⟩ →ₗ[R] C.term ⟨i, Nat.lt_succ_of_lt hi⟩ :=
  ((C.termIsoAt ⟨i + 1, Nat.succ_lt_succ hi⟩).inv ≫
      C.toChainComplex.d (i + 1) i ≫
      (C.termIsoAt ⟨i, Nat.lt_succ_of_lt hi⟩).hom).hom

/-- The displayed differential from degree `i + 1` to degree `i`. -/
abbrev diffAt (i : Fin e) : C.term i.succ →ₗ[R] C.term i.castSucc :=
  C.differential i i.isLt

namespace diffAt

end diffAt

/-- The alternating sum of the ranks in the tail starting at degree `i + 1`. -/
def alternatingRank (i : Fin e) : ℤ :=
  List.alternatingSum <|
    List.ofFn fun k : Fin (e - i) ↦ (C.rank (alternatingRankIndex i k) : ℤ)

namespace alternatingRank

end alternatingRank

/-! ### Positive rank profiles -/

section RankProfile

variable {e : ℕ}

/-- The total rank in the positive degrees of a bounded rank profile. -/
@[stacks 00MS "positive-degree rank profile sum"]
def positiveRankSumProfile (n : Fin (e + 1) → ℕ) : ℕ :=
  ∑ j : Fin e, n j.succ

namespace positiveRankSumProfile

end positiveRankSumProfile

/-- The positive-degree rank sum of a bounded finite free complex. -/
@[stacks 00MS "positive-degree rank sum of a finite-free complex"]
def positiveRankSum (C : _root_.FiniteFreeComplex R e) : ℕ :=
  positiveRankSumProfile C.rank

namespace positiveRankSum

end positiveRankSum

end RankProfile

/-- Each displayed coordinate term is a free `R`-module. -/
@[stacks 00MS "finite-free coordinate term freeness"]
instance (i : Fin (e + 1)) : Module.Free R (C.term i) := inferInstance

/-- Each displayed coordinate term is a finite `R`-module. -/
@[stacks 00MS "finite-free coordinate term finiteness"]
instance (i : Fin (e + 1)) : Module.Finite R (C.term i) := inferInstance

/-- The source-facing positive-degree exactness predicate, restricted to the nonzero range of
a bounded finite free complex. -/
@[stacks 00MS "positive-degree exactness for finite-free complexes"]
def ExactInPositiveDegrees (C : _root_.FiniteFreeComplex R e) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ e → C.toChainComplex.ExactAt j

/-- The short complex formed by two consecutive differentials in degrees `i + 2 → i + 1 → i`. -/
@[stacks 00MS "finite-free adjacent short complex"]
abbrev shortComplexAt (i : ℕ) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk
    (C.toChainComplex.d (i + 2) (i + 1))
    (C.toChainComplex.d (i + 1) i)
    (C.toChainComplex.d_comp_d (i + 2) (i + 1) i)

end FiniteFreeComplex

end
