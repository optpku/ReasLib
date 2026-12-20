/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import Mathlib.RingTheory.Ideal.Quotient.Basic
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Smith.Details
import ReasLib.LinearAlgebra.Matrix.SmithNormalForm.Rectangular

/-!
# PID Module Structure Details

A presentation matrix has PID module structure when invertible row and column
transformations put it in Smith normal form. Ordered invariant factors describe
the cyclic quotients in a module decomposition.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

variable {R : Type v} {rel gen : Type u}

/--
Matrix-level finite-presentation module-structure payload.

`rel` indexes relations and `gen` indexes generators.  The matrix presents the
cokernel of the relation map; Smith normal form records the free and cyclic
summand data.
-/
structure PIDModuleStructureData
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    (A : Matrix rel gen R) where
  P : Matrix rel rel R
  Q : Matrix gen gen R
  D : Matrix rel gen R
  invertible_P : GaussInvertibleMatrix P
  invertible_Q : GaussInvertibleMatrix Q
  smith_D : IsSmithNormalForm D
  equation : D = P * A * Q

/--
Two-sided equivalence of a presentation matrix to strengthened Smith normal form,
with explicit invertible row and column transformations.
-/
abbrev PresentedPIDModuleStructureData
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    (A : Matrix rel gen R) :=
  PIDModuleStructureData A

/--
The presentation matrix `A` admits a two-sided invertible reduction to
strengthened Smith normal form.
-/
def HasPresentedPIDModuleStructure
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    (A : Matrix rel gen R) : Prop :=
  Nonempty (PresentedPIDModuleStructureData A)

/--
The presentation matrix `A` is equivalent to a Smith normal-form presentation
by invertible changes of relation and generator coordinates.
-/
def HasPIDModuleStructure
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    (A : Matrix rel gen R) : Prop :=
  HasPresentedPIDModuleStructure A

/-- The two predicates express the same Smith reduction of the presentation matrix. -/
@[simp] theorem hasPIDModuleStructure_iff
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} :
    HasPIDModuleStructure A ↔ HasPresentedPIDModuleStructure A :=
  Iff.rfl

/-- Existence of a Smith reduction is equivalent to PID presentation structure. -/
theorem hasPresentedPIDModuleStructure_iff
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} :
    HasPresentedPIDModuleStructure A ↔ HasPIDModuleStructure A :=
  Iff.rfl

/--
Finite ordered invariant factors for a PID module decomposition.

The enumeration `order` determines the sequence in which each invariant factor
divides its successor.
-/
structure PIDInvariantFactorData (R : Type v) [Semiring R] where
  ι : Type u
  fintype_ι : Fintype ι
  order : Fin (@Fintype.card ι fintype_ι) ≃ ι
  invariantFactor : ι → R
  divisibility_chain : ∀ k : Fin (@Fintype.card ι fintype_ι),
    (hnext : (k : Nat) + 1 < @Fintype.card ι fintype_ι) →
      invariantFactor (order k) ∣
        invariantFactor (order ⟨(k : Nat) + 1, hnext⟩)

namespace PIDInvariantFactorData

/-- Number of cyclic quotient factors, including any zero invariant factors. -/
def length [Semiring R] (torsionData : PIDInvariantFactorData.{u, v} R) : Nat :=
  @Fintype.card torsionData.ι torsionData.fintype_ι

/-- The invariant factor at an ordered position. -/
def orderedInvariantFactor [Semiring R]
    (torsionData : PIDInvariantFactorData.{u, v} R)
    (k : Fin torsionData.length) : R :=
  torsionData.invariantFactor (torsionData.order k)

/-- Each ordered invariant factor divides the next one when it exists. -/
theorem orderedInvariantFactor_divides_next [Semiring R]
    (torsionData : PIDInvariantFactorData.{u, v} R)
    (k : Fin torsionData.length)
    (hnext : (k : Nat) + 1 < torsionData.length) :
    torsionData.orderedInvariantFactor k ∣
      torsionData.orderedInvariantFactor ⟨(k : Nat) + 1, hnext⟩ :=
  torsionData.divisibility_chain k hnext

/--
Extract the invariant factors from strengthened Smith normal-form data in the
order of its diagonal pivots.
-/
noncomputable def ofSmithNormalFormData
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (data : SmithNormalFormData D) :
    PIDInvariantFactorData R where
  ι := data.r
  fintype_ι := data.fintype_r
  order := data.order
  invariantFactor := data.diag
  divisibility_chain := data.divides_chain

/--
Extract invariant factors from the strengthened Smith predicate.  This uses
classical choice because `IsSmithNormalForm` is a proposition.
-/
noncomputable def ofSmithNormalForm
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (hD : IsSmithNormalForm D) :
    PIDInvariantFactorData R :=
  ofSmithNormalFormData (Classical.choice hD)

/--
Extend the ordered Smith invariant factors by a tail of zero factors.

A zero cyclic summand is `R/(0)`, hence represents one free coordinate while
keeping the target in the uniform product-of-cyclic-quotients shape.  This is
the quotient-model shape used for cokernels of rectangular Smith matrices:
diagonal invariant factors come first, followed by zero factors for generator
coordinates not hit by a Smith pivot.
-/
noncomputable def ofSmithNormalFormDataWithZeroTail
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (data : SmithNormalFormData D) (zeroTail : Nat) :
    PIDInvariantFactorData R where
  ι := Fin (data.card + zeroTail)
  fintype_ι := inferInstance
  order := finCongr (Fintype.card_fin (data.card + zeroTail))
  invariantFactor := fun i =>
    if h : (i : Nat) < data.card then
      data.diag (data.order ⟨i, h⟩)
    else 0
  divisibility_chain := by
    intro k hnext
    by_cases hknext : (k : Nat) + 1 < data.card
    · have hk : (k : Nat) < data.card := Nat.lt_of_succ_lt hknext
      simpa [finCongr, hk, hknext] using
        data.divides_chain ⟨(k : Nat), hk⟩ hknext
    · by_cases hk : (k : Nat) < data.card
      · simp [finCongr, hk, hknext]
      · simp [finCongr, hk, hknext]

/--
Choice-based version of `ofSmithNormalFormDataWithZeroTail` from the Smith
normal-form predicate.
-/
noncomputable def ofSmithNormalFormWithZeroTail
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (hD : IsSmithNormalForm D) (zeroTail : Nat) :
    PIDInvariantFactorData R :=
  ofSmithNormalFormDataWithZeroTail (Classical.choice hD) zeroTail

end PIDInvariantFactorData

namespace SmithNormalFormData

/--
The coordinate submodule generated by the Smith diagonal factor in a generator
column.  Non-pivot generator columns get `⊥`, corresponding to a free
`R/(0)` quotient coordinate.
-/
noncomputable def columnSubmodule
    [CommRing R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (data : SmithNormalFormData D) (j : gen) :
    Submodule R R :=
  @dite _ (∃ k : data.r, data.col k = j)
    (@Fintype.decidableExistsFintype data.r (fun k => data.col k = j)
      (fun _ => inferInstance) data.fintype_r)
    (fun h => Ideal.span ({data.diag (Classical.choose h)} : Set R))
    (fun _ => ⊥)

/-- A pivot column has coordinate submodule generated by its diagonal factor. -/
@[simp] theorem columnSubmodule_col
    [CommRing R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (data : SmithNormalFormData D) (k : data.r) :
    data.columnSubmodule (data.col k) =
      Ideal.span ({data.diag k} : Set R) := by
  classical
  rw [columnSubmodule]
  have hExists : ∃ k' : data.r, data.col k' = data.col k := ⟨k, rfl⟩
  simp only [hExists, ↓reduceDIte]
  have hChoose :
      Classical.choose hExists = k :=
    data.col_injective (Classical.choose_spec hExists)
  rw [hChoose]

/-- A column outside the Smith pivots has zero coordinate submodule. -/
theorem columnSubmodule_eq_bot_of_not_col
    [CommRing R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {D : Matrix rel gen R} (data : SmithNormalFormData D) {j : gen}
    (hj : ∀ k : data.r, data.col k ≠ j) :
    data.columnSubmodule j = ⊥ := by
  classical
  rw [columnSubmodule]
  have hnot : ¬∃ k : data.r, data.col k = j := by
    rintro ⟨k, hk⟩
    exact hj k hk
  simp [hnot]

end SmithNormalFormData

/-- The cyclic summand `R / (d)` used in the PID module decomposition. -/
abbrev PIDCyclicSummand (R : Type v) [CommRing R] (d : R) :=
  R ⧸ Ideal.span ({d} : Set R)

/-- Free part of rank `freeRank` in the decomposition model. -/
abbrev PIDModuleFreePart (R : Type v) [CommRing R] (freeRank : Nat) :=
  Fin freeRank → R

/-- Finite product of the cyclic quotients, with a free coordinate `R/(0)`
for each zero invariant factor. -/
abbrev PIDModuleTorsionPart (R : Type v) [CommRing R]
    (torsionData : PIDInvariantFactorData.{u, v} R) :=
  ∀ i : torsionData.ι, PIDCyclicSummand R (torsionData.invariantFactor i)

/--
The free module `R^freeRank` times the finite product `∏ᵢ R/(dᵢ)` of cyclic
quotients. A zero factor `dᵢ` contributes a free coordinate.
-/
abbrev PIDModuleDecompositionModel (R : Type v) [CommRing R]
    (freeRank : Nat) (torsionData : PIDInvariantFactorData.{u, v} R) :=
  PIDModuleFreePart R freeRank × PIDModuleTorsionPart R torsionData

/--
A linear equivalence from `M` to the product of a free part of rank `freeRank`
and cyclic quotients whose invariant factors satisfy the Smith divisibility chain.
-/
structure PIDModuleDecompositionData (R : Type v) (M : Type u)
    [CommRing R] [AddCommGroup M] [Module R M]
    (freeRank : Nat) (torsionData : PIDInvariantFactorData.{u, v} R) where
  decompositionIso :
    M ≃ₗ[R] PIDModuleDecompositionModel R freeRank torsionData

/--
There exists a linear equivalence from `M` to the decomposition model with the
given free rank and ordered invariant factors.
-/
def PIDModuleDecomposition (R : Type v) (M : Type u)
    [CommRing R] [AddCommGroup M] [Module R M]
    (freeRank : Nat) (torsionData : PIDInvariantFactorData.{u, v} R) : Prop :=
  Nonempty (PIDModuleDecompositionData R M freeRank torsionData)

namespace PIDModuleDecomposition

variable [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
variable {freeRank : Nat} {torsionData : PIDInvariantFactorData.{u, v} R}

/-- Extract witness data from the decomposition proposition. -/
noncomputable def data
    (decomp : PIDModuleDecomposition R M freeRank torsionData) :
    PIDModuleDecompositionData R M freeRank torsionData :=
  Classical.choice decomp

/-- Extract the linear equivalence carried by a decomposition proposition. -/
noncomputable def decompositionIso
    (decomp : PIDModuleDecomposition R M freeRank torsionData) :
    M ≃ₗ[R] PIDModuleDecompositionModel R freeRank torsionData :=
  decomp.data.decompositionIso

/-- Forget the decomposition to its free rank. -/
def freeRankOf
    (_decomp : PIDModuleDecomposition R M freeRank torsionData) : Nat :=
  freeRank

/-- Forget the decomposition to its ordered invariant-factor data. -/
def torsionDataOf
    (_decomp : PIDModuleDecomposition R M freeRank torsionData) :
    PIDInvariantFactorData R :=
  torsionData

/-- The invariant factor indexed by a cyclic quotient summand. -/
def invariantFactor
    (_decomp : PIDModuleDecomposition R M freeRank torsionData)
    (i : torsionData.ι) : R :=
  torsionData.invariantFactor i

/-- The cyclic summand indexed by `i`. -/
abbrev cyclicSummand
    (_decomp : PIDModuleDecomposition R M freeRank torsionData)
    (i : torsionData.ι) :=
  PIDCyclicSummand R (torsionData.invariantFactor i)

/-- The ordered invariant-factor divisibility chain carried by the decomposition. -/
theorem invariantFactor_divides_next
    (_decomp : PIDModuleDecomposition R M freeRank torsionData)
    (k : Fin torsionData.length)
    (hnext : (k : Nat) + 1 < torsionData.length) :
    torsionData.orderedInvariantFactor k ∣
      torsionData.orderedInvariantFactor ⟨(k : Nat) + 1, hnext⟩ :=
  torsionData.orderedInvariantFactor_divides_next k hnext

end PIDModuleDecomposition

/-- A free rank and ordered invariant factors for `M`, together with the
existence of a linear equivalence to the corresponding free and cyclic factors. -/
structure PIDModuleDecompositionBridge (R : Type v) (M : Type u)
    [CommRing R] [AddCommGroup M] [Module R M] where
  freeRank : Nat
  torsionData : PIDInvariantFactorData.{u, v} R
  decomposition : PIDModuleDecomposition R M freeRank torsionData

namespace PIDModuleDecompositionBridge

variable [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Construct a module decomposition from a linear equivalence to the model
with free rank `freeRank` and ordered invariant factors `torsionData`. -/
def ofLinearEquiv (freeRank : Nat) (torsionData : PIDInvariantFactorData.{u, v} R)
    (e : M ≃ₗ[R] PIDModuleDecompositionModel R freeRank torsionData) :
    PIDModuleDecompositionBridge R M where
  freeRank := freeRank
  torsionData := torsionData
  decomposition := ⟨⟨e⟩⟩

/-- The supplied decomposition exhibits a free rank and ordered invariant factors
for which `M` admits a linear equivalence to the corresponding model. -/
theorem exists_decomposition (bridge : PIDModuleDecompositionBridge R M) :
    ∃ freeRank torsionData,
      PIDModuleDecomposition R M freeRank torsionData :=
  ⟨bridge.freeRank, bridge.torsionData, bridge.decomposition⟩

end PIDModuleDecompositionBridge

/-- The matrix in a rectangular universe element admits a Smith reduction. -/
def ModuleStructure_P [Semiring R] (x : RectUniverse R) : Prop :=
  HasPIDModuleStructure x.A

/-- The Smith reduction predicate restricted to positive rectangular dimensions. -/
def ModuleStructure_P_sub [Semiring R] (x_sub : PosRectUniverse R) : Prop :=
  ModuleStructure_P (x_sub : RectUniverse R)

/-- The restricted predicate agrees with the rectangular predicate after coercion. -/
@[simp] theorem moduleStructure_P_compat [Semiring R] (x_sub : PosRectUniverse R) :
    ModuleStructure_P_sub x_sub ↔ ModuleStructure_P (x_sub : RectUniverse R) :=
  Iff.rfl

/-- Smith normal form immediately gives the presentation-level structure data. -/
theorem hasPIDModuleStructure_of_smith
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} (hA : HasSmithNormalForm A) :
    HasPIDModuleStructure A := by
  rcases hA with ⟨P, Q, D, hP, hQ, hD, hEq⟩
  exact ⟨{
    P := P
    Q := Q
    D := D
    invertible_P := hP
    invertible_Q := hQ
    smith_D := hD
    equation := hEq
  }⟩

/-- Module-structure data forgets back to Smith normal-form equivalence. -/
theorem smith_of_hasPIDModuleStructure
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} (hA : HasPIDModuleStructure A) :
    HasSmithNormalForm A := by
  rcases hA with ⟨data⟩
  exact ⟨data.P, data.Q, data.D, data.invertible_P, data.invertible_Q,
    data.smith_D, data.equation⟩

/-- Presentation-level data exposes the invariant factors from its Smith payload. -/
noncomputable def PIDModuleStructureData.torsionData
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} (data : PIDModuleStructureData A) :
    PIDInvariantFactorData R :=
  PIDInvariantFactorData.ofSmithNormalForm data.smith_D

/--
Presentation-level invariant factors extended with zero factors for generator
coordinates not represented by Smith diagonal pivots.

The zero tail is the ingredient needed to model the full cokernel of a
rectangular presentation matrix as a product of cyclic quotients.
-/
noncomputable def PIDModuleStructureData.torsionDataWithGeneratorZeroTail
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    {A : Matrix rel gen R} (data : PIDModuleStructureData A) :
    PIDInvariantFactorData R :=
  let smithData := Classical.choice data.smith_D
  PIDInvariantFactorData.ofSmithNormalFormDataWithZeroTail smithData
    (Fintype.card gen - smithData.card)

/-- Zero presentation matrices have module-structure data. -/
theorem hasPIDModuleStructure_zero
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen] :
    HasPIDModuleStructure (0 : Matrix rel gen R) :=
  hasPIDModuleStructure_of_smith hasSmithNormalForm_zero

/-- Base witness for presentation matrices with empty relation index type. -/
theorem base_moduleStructure_empty_rows
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    [IsEmpty rel] (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  hasPIDModuleStructure_of_smith (base_smith_empty_rows A)

/-- Base witness for presentation matrices with empty generator index type. -/
theorem base_moduleStructure_empty_cols
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    [IsEmpty gen] (A : Matrix rel gen R) :
    HasPIDModuleStructure A :=
  hasPIDModuleStructure_of_smith (base_smith_empty_cols A)

/-- Transport module-structure data across a two-sided invertible equivalence. -/
theorem moduleStructure_transport_twoSidedUnits
    [Semiring R] [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    (P₀ : Matrix rel rel R) (Q₀ : Matrix gen gen R)
    (A B : Matrix rel gen R)
    (hP₀ : GaussInvertibleMatrix P₀) (hQ₀ : GaussInvertibleMatrix Q₀)
    (hB : B = P₀ * A * Q₀)
    (hNF : HasPIDModuleStructure B) :
    HasPIDModuleStructure A := by
  subst B
  rcases hNF with ⟨data⟩
  exact ⟨{
    P := data.P * P₀
    Q := Q₀ * data.Q
    D := data.D
    invertible_P := data.invertible_P.mul hP₀
    invertible_Q := hQ₀.mul data.invertible_Q
    smith_D := data.smith_D
    equation := by
      calc
        data.D = data.P * (P₀ * A * Q₀) * data.Q := data.equation
        _ = (data.P * P₀) * A * (Q₀ * data.Q) := by simp [Matrix.mul_assoc]
  }⟩

/-- Reindexing preserves presentation-level module-structure data. -/
theorem hasPIDModuleStructure_reindex
    [Semiring R] {rel' gen' : Type u}
    [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    [Fintype rel'] [DecidableEq rel'] [Fintype gen'] [DecidableEq gen']
    (er : rel ≃ rel') (eg : gen ≃ gen') {A : Matrix rel gen R}
    (hA : HasPIDModuleStructure A) :
    HasPIDModuleStructure (Matrix.reindex er eg A) := by
  rcases hA with ⟨data⟩
  exact ⟨{
    P := Matrix.reindex er er data.P
    Q := Matrix.reindex eg eg data.Q
    D := Matrix.reindex er eg data.D
    invertible_P := gaussInvertibleMatrix_reindex er data.invertible_P
    invertible_Q := gaussInvertibleMatrix_reindex eg data.invertible_Q
    smith_D := isSmithNormalForm_reindex er eg data.smith_D
    equation := by
      have hEq := congrArg (Matrix.reindex er eg) data.equation
      simpa [Matrix.submatrix_mul_equiv, Matrix.mul_assoc] using hEq
  }⟩

/-- Independent equivalences on relations and generators preserve PID presentation structure. -/
theorem moduleStructure_reindex
    [Semiring R] {rel' gen' : Type u}
    [Fintype rel] [DecidableEq rel] [Fintype gen] [DecidableEq gen]
    [Fintype rel'] [DecidableEq rel'] [Fintype gen'] [DecidableEq gen']
    (er : rel ≃ rel') (eg : gen ≃ gen') {A : Matrix rel gen R}
    (hA : HasPIDModuleStructure A) :
    HasPIDModuleStructure (Matrix.reindex er eg A) :=
  hasPIDModuleStructure_reindex er eg hA

end MatDecompFormal.Instances
