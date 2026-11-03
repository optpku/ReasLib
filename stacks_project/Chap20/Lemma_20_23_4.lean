/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import stacks_project.Chap20.Definition_20_23_1
public import stacks_project.Chap20.Definition_20_23_2
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Opens.Instances

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.Limits
open CategoryTheory.Limits.CompleteLattice
open scoped BigOperators

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]

/- Domain-style sampling for Lemma 20.23.4:
- primary domain: comparison morphisms between the ordinary, ordered, and alternating Čech
  cochain complexes attached to a linearly ordered cover;
- sampled owner declarations:
  `alternatingCechComplex`,
  `alternatingCechInclusion`,
  `cechComplexFunctor`,
  `orderedCechComplexOfOrder`,
  `orderedCechComplex`;
- best owner abstraction: the ordinary Čech complex stays at the canonical owner
  `cechComplexFunctor 𝒰`, the ordered complex stays at the chapter owner `orderedCechComplex 𝒰 F`,
  and the alternating complex is already owned upstream by `alternatingCechComplex 𝒰 F`; this file
  should keep only the ordered/alternating bridge maps.

Source/core/bridge triage:
- `source-facing`: the comparison/projection morphisms of Lemma 20.23.4;
- `core/canonical`: `alternatingCechComplex 𝒰 F`, `alternatingCechInclusion 𝒰 F`,
  `cechComplexFunctor 𝒰`, and `orderedCechComplexOfOrder o 𝒰 F` from earlier in the chapter;
- `bridge/view`: `alternatingCechInclusion`, `cechProjectionToOrderedCech`, and the derived
  composite `alternatingCechProjection`.

Primitive data versus derived API:
- primitive data: the ordered tuple model and the sorting permutation used to compare it with the
  alternating owner;
- derived API: the projection to the ordered Čech complex, the ordered-to-alternating comparison
  morphism, and the resulting composite `alternatingCechProjection`. -/

/-- Sorting an injective tuple produces the corresponding strictly increasing Čech tuple. -/
def sortedStrictCechTupleOfInjective {p : ℕ} (σ : Fin (p + 1) → ι)
    (hσ : Function.Injective σ) : OrderedCechIndex ι p :=
  OrderEmbedding.ofStrictMono (σ ∘ Tuple.sort σ)
    ((Tuple.monotone_sort σ).strictMono_of_injective
      (hσ.comp (Tuple.sort σ).injective))

/-- Sorting after permuting an injective tuple gives the same strictly increasing tuple. -/
theorem sortedStrictCechTupleOfInjective_comp_perm {p : ℕ}
    (σ : Fin (p + 1) → ι) (hσ : Function.Injective σ) (τ : Equiv.Perm (Fin (p + 1))) :
    sortedStrictCechTupleOfInjective (σ ∘ τ) (hσ.comp τ.injective) =
      sortedStrictCechTupleOfInjective σ hσ := by
  have hsortEq : ((σ ∘ τ) ∘ Tuple.sort (σ ∘ τ)) = σ ∘ Tuple.sort σ :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  ext i
  change ((σ ∘ τ) ∘ Tuple.sort (σ ∘ τ)) i = (σ ∘ Tuple.sort σ) i
  simpa [Function.comp_assoc] using congrFun hsortEq i

/-- Sorting after permuting an injective tuple changes the sorting sign by the sign of the
permutation. -/
theorem sign_sort_comp_perm {p : ℕ}
    (σ : Fin (p + 1) → ι) (hσ : Function.Injective σ) (τ : Equiv.Perm (Fin (p + 1))) :
    Equiv.Perm.sign (Tuple.sort (σ ∘ τ)) =
      Equiv.Perm.sign τ * Equiv.Perm.sign (Tuple.sort σ) := by
  have hsortEq : ((σ ∘ τ) ∘ Tuple.sort (σ ∘ τ)) = σ ∘ Tuple.sort σ :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  have hsort : Tuple.sort (σ ∘ τ) = (Tuple.sort σ).trans τ.symm := by
    have htrans : (Tuple.sort (σ ∘ τ)).trans τ = Tuple.sort σ := by
      ext j
      have hj : ((Tuple.sort (σ ∘ τ)).trans τ) j = (Tuple.sort σ) j := by
        apply hσ
        simpa [Function.comp_assoc] using congrFun hsortEq j
      exact congrArg Fin.val hj
    ext i
    have hi : τ ((Tuple.sort (σ ∘ τ)) i) = τ (((Tuple.sort σ).trans τ.symm) i) := by
      change ((Tuple.sort (σ ∘ τ)).trans τ) i = ((Tuple.sort σ).trans τ.symm).trans τ i
      rw [htrans]
      simp
    have hi' : (Tuple.sort (σ ∘ τ)) i = ((Tuple.sort σ).trans τ.symm) i := τ.injective hi
    exact congrArg Fin.val hi'
  calc
    Equiv.Perm.sign (Tuple.sort (σ ∘ τ)) =
        Equiv.Perm.sign ((Tuple.sort σ).trans τ.symm) := by
          rw [hsort]
    _ = Equiv.Perm.sign τ.symm * Equiv.Perm.sign (Tuple.sort σ) := by
          rw [Equiv.Perm.sign_trans]
    _ = Equiv.Perm.sign τ * Equiv.Perm.sign (Tuple.sort σ) := by
          simpa using
            congrArg (fun z : ℤ ↦ z * Equiv.Perm.sign (Tuple.sort σ)) (Equiv.Perm.sign_inv τ)

/-- Sorting an injective tuple does not change the associated Čech intersection. -/
theorem cechIntersection_sortedStrictCechTupleOfInjective
    (𝒰 : ι → Opens X) {p : ℕ} (σ : Fin (p + 1) → ι) (hσ : Function.Injective σ) :
    cechIntersection 𝒰 (sortedStrictCechTupleOfInjective σ hσ) = cechIntersection 𝒰 σ := by
  simpa [sortedStrictCechTupleOfInjective] using
    cechIntersection_comp_perm 𝒰 σ (Tuple.sort σ)

theorem addCommGrpCat_eqToHom_apply_orderedCech {A B : AddCommGrpCat} (h : A = B) (x : A) :
    (AddCommGrpCat.Hom.hom (eqToHom h)) x =
      cast (congrArg (fun Z : AddCommGrpCat ↦ ↥Z) h) x := by
  cases h
  rfl

theorem cast_strictCechSection_eq (𝒰 : ι → Opens X)
    (F : X.Presheaf AddCommGrpCat.{max u v}) {p : ℕ}
    (f : (σ : StrictCechTuple p) → F.obj (op (cechIntersection 𝒰 σ)))
    {σ τ : StrictCechTuple p} (h : σ = τ) :
    cast
        (congrArg
          (fun Z : AddCommGrpCat.{max u v} ↦ ↥Z)
          (congrArg (fun ν : StrictCechTuple p ↦ F.obj (op (cechIntersection 𝒰 ν))) h))
        (f σ) =
      f τ := by
  cases h
  rfl

-- Proof sketch: by construction the comparison map kills tuples with repeated indices and its
-- value on an injective tuple changes by the sign of the reordering permutation.

-- Proof sketch: the extension formula for `c` is linear in the ordered cochain.

-- Proof sketch: the packaged alternating cochain is defined from the linear extension formula for
-- `c`, so additivity is inherited from `orderedCechComparisonToFun`.

-- Proof sketch: applying `c` first extends an ordered cochain by the signed permutation rule, and
-- restricting back with `π` recovers the original ordered coordinates.

-- Proof sketch: the ordered complex and the alternating subcomplex are identified by the explicit
-- comparison maps `c` and `π`, which undo each other on strictly increasing tuples.

