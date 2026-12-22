/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.Splitting.Criterion
public import ReasLib.Algebra.CentralSimple.Centralizer.MaximalCommutative
public import Mathlib.FieldTheory.JacobsonNoether

/-! # Separable Splitting Fields for Central Simple Algebras

Every finite central simple algebra admits a finite separable splitting field.
This is deduced from the existence of separable maximal subfields in the
division-algebra representative (Proposition 11.8.5).

## Main declarations

- `CSA.exists_separable_maximalSubfield` — separable maximal subfield exists in a division algebra
- `CSA.exists_finite_separable_splitting_field` — representative-level existence
- `BrauerGroup.IsSplitBy` — Brauer-class splitting predicate
- `BrauerGroup.isSplitBy_mk` — simp lemma reducing class splitting to representative splitting
- `BrauerGroup.exists_finite_separable_splitting_field` — class-level existence

## References

- [Stacks Project, Tag 0752](https://stacks.math.columbia.edu/tag/0752)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

section

open JacobsonNoether
open Subalgebra
open scoped IntermediateField

variable {k : Type u} [Field k]
variable {D : Type v} [DivisionRing D] [Algebra k D] [FiniteDimensional k D]
  [Algebra.IsCentral k D]

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma inv_mem_centralizer_of_mem_centralizer (K : Subalgebra k D) {x : D}
    (hx : x ∈ Subalgebra.centralizer k (K : Set D)) :
    x⁻¹ ∈ Subalgebra.centralizer k (K : Set D) := by
  rw [Subalgebra.mem_centralizer_iff] at hx ⊢
  intro y hy
  by_cases hx0 : x = 0
  · simp [hx0]
  · calc
      y * x⁻¹ = (x⁻¹ * x) * y * x⁻¹ := by rw [inv_mul_cancel₀ hx0, one_mul]
      _ = x⁻¹ * (x * y) * x⁻¹ := by simp [mul_assoc]
      _ = x⁻¹ * (y * x) * x⁻¹ := by rw [hx y hy]
      _ = x⁻¹ * y * (x * x⁻¹) := by simp [mul_assoc]
      _ = x⁻¹ * y := by rw [mul_inv_cancel₀ hx0, mul_one]

omit [Algebra.IsCentral k D] in
private lemma exists_finrank_maximal_separable_subfield :
    ∃ K : Subalgebra k D, IsField K ∧ Algebra.IsSeparable k K ∧
      ∀ L : Subalgebra k D, IsField L → Algebra.IsSeparable k L →
        Module.finrank k L ≤ Module.finrank k K := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ K : Subalgebra k D, IsField K ∧ Algebra.IsSeparable k K ∧ Module.finrank k K = n
  have hbotField : IsField (⊥ : Subalgebra k D) := by
    exact (Algebra.botEquiv k D).toMulEquiv.isField (Field.toIsField k)
  have hbotSep : Algebra.IsSeparable k (⊥ : Subalgebra k D) := by
    exact (AlgEquiv.Algebra.isSeparable_iff (Algebra.botEquiv k D)).2 inferInstance
  have hP : P 1 := by
    refine ⟨⊥, hbotField, hbotSep, ?_⟩
    simpa using (Subalgebra.finrank_bot : Module.finrank k (⊥ : Subalgebra k D) = 1)
  let n := Nat.findGreatest P (Module.finrank k D)
  have hnP : P n := by
    have hone : 1 ≤ Module.finrank k D := by
      have hbot := Submodule.finrank_le (Subalgebra.toSubmodule (⊥ : Subalgebra k D))
      simpa [Subalgebra.finrank_bot] using hbot
    exact Nat.findGreatest_spec hone hP
  rcases hnP with ⟨K, hKfield, hKsep, hKn⟩
  refine ⟨K, hKfield, hKsep, ?_⟩
  intro L hLfield hLsep
  have hbound : Module.finrank k L ≤ Module.finrank k D := by
    simpa using Submodule.finrank_le (Subalgebra.toSubmodule L)
  have hLn : Module.finrank k L ≤ n := Nat.le_findGreatest hbound ⟨L, hLfield, hLsep, rfl⟩
  omega

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma self_le_centralizer_of_isField
    (K : Subalgebra k D) (hKfield : IsField K) :
    K ≤ Subalgebra.centralizer k (K : Set D) := by
  intro x hx
  rw [Subalgebra.mem_centralizer_iff]
  intro y hy
  exact congrArg Subtype.val (hKfield.mul_comm ⟨y, hy⟩ ⟨x, hx⟩)

private noncomputable def centralizerSubfieldInclusion
    (K : Subalgebra k D) (hKfield : IsField K) :
    K →ₐ[k] Subalgebra.centralizer k (K : Set D) :=
  Subalgebra.inclusion (self_le_centralizer_of_isField (k := k) (D := D) K hKfield)

@[reducible]
private noncomputable def centralizerAlgebra
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    Algebra K (Subalgebra.centralizer k (K : Set D)) :=
  letI : Field K := hKfield.toField
  (centralizerSubfieldInclusion (k := k) (D := D) K hKfield).toRingHom.toAlgebra'
    fun c z ↦ Subtype.ext ((Subalgebra.mem_centralizer_iff (R := k)).mp z.2 c.1 c.2)

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma centralizer_bot_ne_top_of_nontrivial
    (K : Subalgebra k D) (hKfield : IsField K)
    (hCK : Subalgebra.centralizer k (K : Set D) ≠ K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    (⊥ : Subalgebra K (Subalgebra.centralizer k (K : Set D))) ≠ ⊤ := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  have hlt : K < Subalgebra.centralizer k (K : Set D) := by
    exact lt_of_le_of_ne
      (self_le_centralizer_of_isField (k := k) (D := D) K hKfield) hCK.symm
  rcases SetLike.exists_of_lt hlt with ⟨x, hxC, hxK⟩
  intro hbot
  have hxbot :
      (⟨x, hxC⟩ : Subalgebra.centralizer k (K : Set D)) ∈
        (⊥ : Subalgebra K (Subalgebra.centralizer k (K : Set D))) := by
    rw [hbot]
    exact Algebra.mem_top
  rw [Algebra.mem_bot] at hxbot
  rcases hxbot with ⟨a, ha⟩
  apply hxK
  have hxa : (a : D) = x := congrArg Subtype.val ha
  rw [← hxa]
  exact a.2

private noncomputable def adjoinRootLiftOfAeval {R : Type u} [CommRing R] {S : Type v} [Ring S]
    [Algebra R S] (p : Polynomial R) (x : S) (hx : Polynomial.aeval x p = 0) :
    AdjoinRoot p →ₐ[R] S :=
  Ideal.Quotient.liftₐ (Ideal.span {p}) (Polynomial.aeval x) fun g hg ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
    rw [map_mul, hx, zero_mul]

private lemma adjoinRootLiftOfAeval_root {R : Type u} [CommRing R] {S : Type v} [Ring S]
    [Algebra R S] (p : Polynomial R) (x : S) (hx : Polynomial.aeval x p = 0) :
    adjoinRootLiftOfAeval p x hx (AdjoinRoot.root p) = x := by
  exact Polynomial.aeval_X x

private noncomputable def adjoinRootToAmbient_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    (x : Subalgebra.centralizer k (K : Set D)) → AdjoinRoot (minpoly K x) →ₐ[k] D :=
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  letI : IsScalarTower k K (Subalgebra.centralizer k (K : Set D)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  fun x ↦
    (Subalgebra.centralizer k (K : Set D)).val.comp <|
      AlgHom.restrictScalars k <|
        adjoinRootLiftOfAeval (minpoly K x) x (minpoly.aeval K x)

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma adjoinRootToAmbient_of_centralizer_element_root
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D),
      adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x
          (AdjoinRoot.root (minpoly K x)) = x.1 := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  intro x
  simp [adjoinRootToAmbient_of_centralizer_element, adjoinRootLiftOfAeval_root]

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma subfield_le_adjoinRoot_range_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D),
      K ≤ (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  intro x a ha
  let a' : K := ⟨a, ha⟩
  refine ⟨algebraMap K (AdjoinRoot (minpoly K x)) a', ?_⟩
  have h := (adjoinRootLiftOfAeval (minpoly K x) x (minpoly.aeval K x)).commutes a'
  calc (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x)
        (algebraMap K (AdjoinRoot (minpoly K x)) a')
      = ((adjoinRootLiftOfAeval (minpoly K x) x (minpoly.aeval K x))
          (algebraMap K (AdjoinRoot (minpoly K x)) a') : D) := rfl
    _ = a := by
          rw [h]
          rfl

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma centralizer_element_mem_adjoinRoot_range_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D),
      x.1 ∈ (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  intro x
  refine ⟨AdjoinRoot.root (minpoly K x), ?_⟩
  exact adjoinRootToAmbient_of_centralizer_element_root (k := k) (D := D) K hKfield x

omit [FiniteDimensional k D] [Algebra.IsCentral k D] in
private lemma adjoinRoot_range_strict_of_nontrivial_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D),
      x ∉ (⊥ : Subalgebra K (Subalgebra.centralizer k (K : Set D))) →
      K < (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  intro x hx
  refine lt_of_le_of_ne
    (subfield_le_adjoinRoot_range_of_centralizer_element (k := k) (D := D) K hKfield x) ?_
  intro hEq
  have hxrange :
      x.1 ∈ (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range :=
    centralizer_element_mem_adjoinRoot_range_of_centralizer_element
      (k := k) (D := D) K hKfield x
  have hxK : x.1 ∈ K := by
    simpa [hEq] using hxrange
  apply hx
  rw [Algebra.mem_bot]
  exact ⟨⟨x.1, hxK⟩, rfl⟩

omit [Algebra.IsCentral k D] in
private lemma finiteDimensional_centralizer_over_subfield
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    FiniteDimensional K (Subalgebra.centralizer k (K : Set D)) := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  letI : FiniteDimensional k K :=
    FiniteDimensional.of_injective K.val.toLinearMap Subtype.val_injective
  letI : FiniteDimensional K D := FiniteDimensional.right k K D
  let iCD : Subalgebra.centralizer k (K : Set D) →ₗ[K] D :=
    { toFun := Subtype.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective iCD fun x y hxy ↦ Subtype.ext hxy

private noncomputable def adjoinRoot_range_algEquiv_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    (x : Subalgebra.centralizer k (K : Set D)) →
      AdjoinRoot (minpoly K x) ≃ₐ[k]
        (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range :=
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  letI : FiniteDimensional K (Subalgebra.centralizer k (K : Set D)) :=
    finiteDimensional_centralizer_over_subfield (k := k) (D := D) K hKfield
  letI : Algebra.IsAlgebraic K (Subalgebra.centralizer k (K : Set D)) :=
    Algebra.IsAlgebraic.of_finite K _
  fun x ↦
    letI : Fact (Irreducible (minpoly K x)) :=
      ⟨minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral⟩
    AlgEquiv.ofInjectiveField
      (adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x)

omit [Algebra.IsCentral k D] in
private lemma adjoinRoot_range_isField_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D),
      IsField
        ((adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range) := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  letI : FiniteDimensional K (Subalgebra.centralizer k (K : Set D)) :=
    finiteDimensional_centralizer_over_subfield (k := k) (D := D) K hKfield
  letI : Algebra.IsAlgebraic K (Subalgebra.centralizer k (K : Set D)) :=
    Algebra.IsAlgebraic.of_finite K _
  intro x
  letI : Fact (Irreducible (minpoly K x)) :=
    ⟨minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral⟩
  exact (adjoinRoot_range_algEquiv_of_centralizer_element
      (k := k) (D := D) K hKfield x).symm.toMulEquiv.isField
    (Field.toIsField (AdjoinRoot (minpoly K x)))

omit [Algebra.IsCentral k D] in
private lemma adjoinRoot_range_isSeparable_of_centralizer_element
    (K : Subalgebra k D) (hKfield : IsField K) (hKsep : Algebra.IsSeparable k K) :
    letI : Field K := hKfield.toField
    letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
      centralizerAlgebra (k := k) (D := D) K hKfield
    ∀ x : Subalgebra.centralizer k (K : Set D), IsSeparable K x →
      Algebra.IsSeparable k
        ((adjoinRootToAmbient_of_centralizer_element (k := k) (D := D) K hKfield x).range) := by
  letI : Field K := hKfield.toField
  letI : Algebra K (Subalgebra.centralizer k (K : Set D)) :=
    centralizerAlgebra (k := k) (D := D) K hKfield
  intro x hxsep
  let e := adjoinRoot_range_algEquiv_of_centralizer_element (k := k) (D := D) K hKfield x
  have hxint : IsIntegral K x := IsSeparable.isIntegral hxsep
  letI : Fact (Irreducible (minpoly K x)) := ⟨minpoly.irreducible hxint⟩
  let y : AdjoinRoot (minpoly K x) := AdjoinRoot.root (minpoly K x)

  have hysep : IsSeparable K y := by
    simpa [y, IsSeparable, AdjoinRoot.minpoly_root (minpoly.ne_zero hxint), minpoly.monic hxint]
      using hxsep
  have hsimple : Algebra.IsSeparable K K⟮y⟯ :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
      (F := K) (E := AdjoinRoot (minpoly K x))).2 hysep
  have htop : K⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top (p := minpoly K x)
  have hsourceK : Algebra.IsSeparable K (AdjoinRoot (minpoly K x)) := by
    have hsourceTop :
        Algebra.IsSeparable K (⊤ : IntermediateField K (AdjoinRoot (minpoly K x))) :=
      AlgEquiv.Algebra.isSeparable (IntermediateField.equivOfEq htop)
    exact AlgEquiv.Algebra.isSeparable (IntermediateField.topEquiv :
      (⊤ : IntermediateField K (AdjoinRoot (minpoly K x))) ≃ₐ[K] AdjoinRoot (minpoly K x))
  letI : Algebra.IsSeparable K (AdjoinRoot (minpoly K x)) := hsourceK
  letI : IsScalarTower k K (AdjoinRoot (minpoly K x)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra.IsSeparable k (AdjoinRoot (minpoly K x)) :=
    Algebra.IsSeparable.trans k K (AdjoinRoot (minpoly K x))
  exact AlgEquiv.Algebra.isSeparable e

end

namespace CSA

variable {k : Type u} [Field k]
variable (A : CSA.{u, v} k)

end CSA

namespace BrauerGroup

variable {k : Type u} [Field k]
variable (A : Br.{u, v} k)
variable (L : Type w) [Field L] [Algebra k L]

/-- A Brauer class is split by `L` if it admits a finite central simple representative split by
`L`. -/
def IsSplitBy : Prop :=
  ∃ B : CSA.{u, max u v} k, (Quotient.mk _ B : Br(k)) = A ∧ B.IsSplitBy L

end BrauerGroup

end
