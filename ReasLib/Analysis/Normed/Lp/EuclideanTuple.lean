/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Euclidean geometry on dependent tuples

A finite dependent tuple of real inner product spaces inherits the norm and inner
product of `PiLp 2`. The Riesz functional of a tuple evaluates as the sum of the
block inner products. When the tuple space is finite-dimensional, it is complete
in the transported norm, and each block is finite-dimensional, proper, and complete.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 11.
-/

@[expose] public section

noncomputable section

universe u v

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- The coordinate-preserving continuous linear equivalence from raw tuples to the `PiLp 2`
product. -/
private def rawToPiLp : ((i : ι) → Ei i) ≃L[ℝ] PiLp 2 Ei :=
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)

/-- The raw dependent tuple equipped with the ℓ² norm transported from `PiLp 2`. -/
@[reducible] def rawTupleNormedAddCommGroup :
    NormedAddCommGroup ((i : ι) → Ei i) :=
  PiLp.normedAddCommGroupToPi (p := (2 : ENNReal)) Ei

-- Local declaration justification: the scalar norm law, completeness and Riesz evaluation use the transported
-- ℓ² metric on raw tuples. Select it over the ordinary Pi norm in this section.
-- Local instance justification (noncanonical choice): the raw tuple Riesz map uses the transported PiLp 2 norm and pairing.
local instance (priority := 2000) : SeminormedAddCommGroup ((i : ι) → Ei i) :=
  rawTupleNormedAddCommGroup.toSeminormedAddCommGroup

/-- The usual pointwise scalar action satisfies the normed-space law for the transported ℓ² norm. -/
@[reducible] def rawTupleNormedSpace :
    @NormedSpace ℝ ((i : ι) → Ei i) _ rawTupleNormedAddCommGroup.toSeminormedAddCommGroup := by
  exact PiLp.normedSpaceSeminormedAddCommGroupToPi (p := (2 : ENNReal)) (α := Ei) (R := ℝ)

/-- The real inner product on raw tuples pulled back from the Euclidean `PiLp 2` product. -/
@[reducible] def rawTupleInnerProductSpace :
    @InnerProductSpace ℝ ((i : ι) → Ei i) _
      rawTupleNormedAddCommGroup.toSeminormedAddCommGroup := by
  refine
    { rawTupleNormedSpace (ι := ι) (Ei := Ei) with
      inner := fun x y ↦
        inner ℝ
          (WithLp.toLp 2 x : PiLp 2 Ei)
          (WithLp.toLp 2 y : PiLp 2 Ei)
      norm_sq_eq_re_inner := ?_
      conj_inner_symm := ?_
      add_left := ?_
      smul_left := ?_ }
  · intro x
    change ‖(WithLp.toLp 2 x : PiLp 2 Ei)‖ ^ 2 =
      RCLike.re
        (inner ℝ
          (WithLp.toLp 2 x : PiLp 2 Ei)
          (WithLp.toLp 2 x : PiLp 2 Ei))
    simpa using
      (InnerProductSpace.norm_sq_eq_re_inner
        (𝕜 := ℝ)
        (E := PiLp 2 Ei)
        (WithLp.toLp 2 x : PiLp 2 Ei))
  · intro x y
    simpa using
      (real_inner_comm
        (WithLp.toLp 2 x : PiLp 2 Ei)
        (WithLp.toLp 2 y : PiLp 2 Ei))
  · intro x y z
    simpa using
      (inner_add_left
        (WithLp.toLp 2 x : PiLp 2 Ei)
        (WithLp.toLp 2 y : PiLp 2 Ei)
        (WithLp.toLp 2 z : PiLp 2 Ei))
  · intro x y r
    simpa using
      (inner_smul_left
        (WithLp.toLp 2 x : PiLp 2 Ei)
        (WithLp.toLp 2 y : PiLp 2 Ei)
        r)

-- Local instance justification (noncanonical choice): completeness and Riesz evaluation use the transported ℓ² metric and pairing.
attribute [local instance 2000] rawTupleNormedAddCommGroup rawTupleNormedSpace
  rawTupleInnerProductSpace

/-- The raw tuple-space Riesz functional evaluates as the finite sum of
the blockwise inner products. -/
theorem rawTupleToDual_apply
    (v w : (i : ι) → Ei i) :
    (InnerProductSpace.toDualMap ℝ ((i : ι) → Ei i) v) w =
      ∑ i, inner ℝ (v i) (w i) := by
  -- Rewrite the transported raw-tuple pairing through the canonical `PiLp` owner.
  rw [InnerProductSpace.toDualMap_apply_apply]
  change inner ℝ ((rawToPiLp (ι := ι) (Ei := Ei)) v) ((rawToPiLp (ι := ι) (Ei := Ei)) w) =
    ∑ i, inner ℝ (v i) (w i)
  simpa [rawToPiLp] using
    (PiLp.inner_apply
      ((rawToPiLp (ι := ι) (Ei := Ei)) v)
      ((rawToPiLp (ι := ι) (Ei := Ei)) w))

variable [hrawTupleFiniteDimensional : FiniteDimensional ℝ ((i : ι) → Ei i)]

/-- Ambient finite-dimensionality also holds for the module of the transported ℓ² geometry. -/
theorem rawTupleFiniteDimensional :
    @FiniteDimensional ℝ ((i : ι) → Ei i) Real.instDivisionRing
      rawTupleNormedAddCommGroup.toAddCommGroup
      rawTupleInnerProductSpace.toModule :=
  hrawTupleFiniteDimensional

/-- A finite-dimensional raw tuple with the transported ℓ² norm is complete. -/
theorem rawTupleCompleteSpace :
    @CompleteSpace ((i : ι) → Ei i)
      rawTupleNormedAddCommGroup.toUniformSpace :=
  FiniteDimensional.complete ℝ ((i : ι) → Ei i)

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [hrawTupleFiniteDimensional : FiniteDimensional ℝ ((i : ι) → Ei i)]

/-- Each block space inherits finite dimensionality from the ambient
product space. -/
theorem blockFiniteDimensional (j : ι) : FiniteDimensional ℝ (Ei j) := by
  classical
  let projj : ((i : ι) → Ei i) →ₗ[ℝ] Ei j := LinearMap.proj j
  let hsurj : Function.Surjective projj := by
    intro y
    refine ⟨Pi.single j y, ?_⟩
    change Pi.single j y j = y
    simp
  exact FiniteDimensional.of_surjective projj hsurj

/-- Every block space is proper because it is finite-dimensional. -/
theorem blockProperSpace (j : ι) : ProperSpace (Ei j) :=
  @FiniteDimensional.proper ℝ _ (Ei j) _ _ _ (blockFiniteDimensional j)

/-- Every block space is complete because it is finite-dimensional. -/
theorem blockCompleteSpace (j : ι) : CompleteSpace (Ei j) :=
  @FiniteDimensional.complete ℝ (Ei j) _ _ _ _ _ _ _ _ (blockFiniteDimensional j)

end
