/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean coordinate splitting

Insertion and removal of a distinguished coordinate give inverse continuous linear
maps between Euclidean space and the product of its complementary coordinates with the real line.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace EuclideanSpace

/-- Fixed-coordinate product coordinates insert back
into the ambient Euclidean space by a continuous linear map. -/
@[expose] def insertCoordinateMap
    {n : ℕ}
    (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let f : EuclideanSpace ℝ (Fin n) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p ↦
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
          (@Fin.insertNth (n := n) (α := fun _ : Fin (n + 1) => ℝ) i p.2
            ((EuclideanSpace.equiv (Fin n) ℝ) p.1))
      map_add' := by
        -- The coordinate insertion is pointwise additive in the product variables.
        intro p q
        apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
        ext j
        simp
      map_smul' := by
        -- Scalar multiplication is also coordinatewise after passing to the function model.
        intro c p
        apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
        ext j
        by_cases hj : j = i
        · subst hj
          simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp }
  exact ⟨f, f.continuous_of_finiteDimensional⟩

/-- Deleting one distinguished coordinate is the
continuous linear inverse to `insertCoordinateMap`. -/
@[expose] def removeCoordinateMap
    {n : ℕ}
    (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ := by
  let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    { toFun := fun x ↦
        ( (EuclideanSpace.equiv (Fin n) ℝ).symm
            (fun j ↦ x (i.succAbove j)),
          x i )
      map_add' := by
        -- Removing the distinguished coordinate is coordinatewise additive.
        intro x y
        ext
        · simp
        · simp
      map_smul' := by
        -- Scalar multiplication is preserved in every remaining coordinate.
        intro c x
        ext
        · simp
        · simp }
  exact ⟨f, f.continuous_of_finiteDimensional⟩

/-- The fixed-coordinate insertion map is smooth, so
it can be fed to the implicit-function theorem without reopening the transport
to plain coordinate tuples. -/
lemma contDiff_insertCoordinateMap
    {n : ℕ}
    (i : Fin (n + 1)) :
    ContDiff ℝ 2 (insertCoordinateMap i) := by
  simpa [insertCoordinateMap] using (insertCoordinateMap i).contDiff

/-- The inserted coordinate really is the distinguished
scalar coordinate in the ambient space. -/
lemma insertCoordinateMap_apply_self
    {n : ℕ}
    (i : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    (insertCoordinateMap i p).ofLp i = p.2 := by
  -- Evaluate the bundled coordinate insertion at the distinguished slot.
  simp [insertCoordinateMap]

/-- Away from the distinguished coordinate, the
insertion map recovers the original base coordinates. -/
lemma insertCoordinateMap_apply_succAbove
    {n : ℕ}
    (i : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin n) × ℝ)
    (j : Fin n) :
    (insertCoordinateMap i p).ofLp (i.succAbove j) = p.1.ofLp j := by
  -- The remaining coordinates are untouched by the insertion.
  simp [insertCoordinateMap]

/-- Removing the distinguished coordinate recovers the
ambient coordinates away from that slot. -/
lemma removeCoordinateMap_apply_succAbove
    {n : ℕ}
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1)))
    (j : Fin n) :
    (removeCoordinateMap i x).1.ofLp j = x (i.succAbove j) := by
  -- Evaluate the deleted-coordinate map in the surviving base direction.
  simp [removeCoordinateMap]

/-- Removing the distinguished coordinate remembers
that scalar coordinate in the second product component. -/
lemma removeCoordinateMap_apply_self
    {n : ℕ}
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (removeCoordinateMap i x).2 = x i := by
  -- The second component is exactly the deleted coordinate.
  rfl

/-- Deleting a coordinate after inserting it recovers
the original product point. -/
lemma removeCoordinateMap_insertCoordinateMap
    {n : ℕ}
    (i : Fin (n + 1))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) :
    removeCoordinateMap i (insertCoordinateMap i p) = p := by
  -- The two coordinate transports were designed to be inverse on the product side.
  ext
  · simp [removeCoordinateMap_apply_succAbove, insertCoordinateMap_apply_succAbove]
  · simp [removeCoordinateMap_apply_self, insertCoordinateMap_apply_self]

/-- Deleting the distinguished basis vector produces
the pure vertical product basis vector. -/
lemma removeCoordinateMap_single_self
    {n : ℕ}
    (i : Fin (n + 1))
    (t : ℝ) :
    removeCoordinateMap i (EuclideanSpace.single i t) =
      ((0 : EuclideanSpace ℝ (Fin n)), t) := by
  -- The deleted coordinate becomes the scalar component, and every surviving base coordinate
  -- vanishes on the distinguished ambient basis vector.
  apply Prod.ext
  · apply PiLp.ext
    intro j
    simp [removeCoordinateMap_apply_succAbove, EuclideanSpace.single]
  · simp [removeCoordinateMap_apply_self, EuclideanSpace.single]

/-- Deleting a complementary ambient basis vector
produces the matching pure base product basis vector. -/
lemma removeCoordinateMap_single_succAbove
    {n : ℕ}
    (i : Fin (n + 1))
    (j : Fin n)
    (t : ℝ) :
    removeCoordinateMap i (EuclideanSpace.single (i.succAbove j) t) =
      ((EuclideanSpace.single j t : EuclideanSpace ℝ (Fin n)), 0) := by
  -- The complementary ambient basis vector survives entirely in the base coordinates while the
  -- deleted scalar slot is zero.
  apply Prod.ext
  · apply PiLp.ext
    intro k
    by_cases hk : k = j
    · subst hk
      simp [removeCoordinateMap_apply_succAbove, EuclideanSpace.single]
    · simp [removeCoordinateMap_apply_succAbove, EuclideanSpace.single, hk]
  · simp [removeCoordinateMap_apply_self, EuclideanSpace.single]

/-- Inserting the removed coordinate data reconstructs
the original ambient point. -/
lemma insertCoordinateMap_removeCoordinateMap
    {n : ℕ}
    (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    insertCoordinateMap i (removeCoordinateMap i x) = x := by
  -- Check the distinguished coordinate and the complementary coordinates separately.
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  ext j
  by_cases hj : j = i
  · subst hj
    simp [removeCoordinateMap_apply_self, insertCoordinateMap_apply_self]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [removeCoordinateMap_apply_succAbove, insertCoordinateMap_apply_succAbove]

/-- Inserting the distinguished coordinate is a continuous linear equivalence. -/
lemma insertCoordinateMap_isInvertible
    {n : ℕ}
    (i : Fin (n + 1)) :
    (insertCoordinateMap i).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.ofBijective (insertCoordinateMap i) ?_ ?_, rfl⟩
  · refine LinearMap.ker_eq_bot.mpr ?_
    intro p q hpq
    have h := congrArg (removeCoordinateMap i) hpq
    simpa [removeCoordinateMap_insertCoordinateMap] using h
  · refine LinearMap.range_eq_top.mpr ?_
    intro x
    refine ⟨removeCoordinateMap i x, ?_⟩
    simp [insertCoordinateMap_removeCoordinateMap]

/-- Inserting one split coordinate preserves ambient
volume after passing through the standard coordinate measurable equivalences. -/
lemma insertCoordinateMap_measurePreserving
    {n : ℕ}
    (i : Fin (n + 1)) :
    MeasureTheory.MeasurePreserving
      (insertCoordinateMap i)
      (MeasureTheory.volume)
      (MeasureTheory.volume) := by
  let eBase : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  let eAmb : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let eProd : EuclideanSpace ℝ (Fin n) × ℝ ≃ᵐ ((Fin n → ℝ) × ℝ) :=
    MeasurableEquiv.prodCongr eBase (MeasurableEquiv.refl ℝ)
  let eSwap : ((Fin n → ℝ) × ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
    MeasurableEquiv.prodComm
  let eInsert : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  let e : EuclideanSpace ℝ (Fin n) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    eProd.trans <| eSwap.trans <| eInsert.trans eAmb.symm
  have heq :
      (e : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1))) =
        insertCoordinateMap i := by
    funext p
    -- Compare the inserted coordinates after transporting both sides to plain functions.
    apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
    ext j
    by_cases hj : j = i
    · subst hj
      calc
        (e p).ofLp j = (eSwap (eProd p)).1 := by
          simp [e, eInsert, eAmb, MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.toLp_apply]
        _ = p.2 := by
          rfl
        _ = ((insertCoordinateMap j) p).ofLp j := by
          simpa using (insertCoordinateMap_apply_self j p).symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      calc
        (e p).ofLp (i.succAbove k) = (eSwap (eProd p)).2 k := by
          simp [e, eInsert, eAmb, MeasurableEquiv.piFinSuccAbove_symm_apply, PiLp.toLp_apply]
        _ = p.1.ofLp k := by
          rfl
        _ = ((insertCoordinateMap i) p).ofLp (i.succAbove k) := by
          simpa using (insertCoordinateMap_apply_succAbove i p k).symm
  have hBase :
      MeasureTheory.MeasurePreserving eBase MeasureTheory.volume MeasureTheory.volume := by
    -- The standard Euclidean coordinates are an isometric measurable equivalence.
    simpa [eBase] using
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have hAmb :
      MeasureTheory.MeasurePreserving eAmb MeasureTheory.volume MeasureTheory.volume := by
    -- The ambient Euclidean coordinates are handled the same way.
    simpa [eAmb] using
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  have hProd :
      MeasureTheory.MeasurePreserving eProd MeasureTheory.volume MeasureTheory.volume := by
    -- Product coordinates preserve volume because each factor does.
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod]
    simpa [eProd, MeasurableEquiv.prodCongr] using
      hBase.prod (MeasureTheory.MeasurePreserving.id MeasureTheory.volume)
  have hSwap :
      MeasureTheory.MeasurePreserving eSwap MeasureTheory.volume MeasureTheory.volume := by
    -- Swapping the two product coordinates does not change product volume.
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod]
    simpa [eSwap, MeasurableEquiv.prodComm] using (MeasureTheory.Measure.measurePreserving_swap :
      MeasureTheory.MeasurePreserving Prod.swap
        (MeasureTheory.volume.prod MeasureTheory.volume)
        (MeasureTheory.volume.prod MeasureTheory.volume))
  have hInsert :
      MeasureTheory.MeasurePreserving eInsert MeasureTheory.volume MeasureTheory.volume := by
    -- Inserting the distinguished scalar coordinate is the standard `Fin.succAbove` permutation.
    simpa [eInsert] using
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have hcomp :
      MeasureTheory.MeasurePreserving e MeasureTheory.volume MeasureTheory.volume := by
    -- Compose the four canonical coordinate transports.
    convert hAmb.symm.comp (hInsert.comp (hSwap.comp hProd)) using 1
    ext p
    rfl
  simpa [heq] using hcomp

/-- The fixed-coordinate insertion map is globally
Lipschitz, so later graph-image arguments can transport product-coordinate
patches to the ambient Euclidean space with one stable measure bound. -/
lemma insertCoordinateMap_lipschitz
    {n : ℕ}
    (i : Fin (n + 1)) :
    LipschitzWith ‖insertCoordinateMap i‖₊ (insertCoordinateMap i) := by
  -- The operator norm of the bundled linear map gives the correct global Lipschitz control.
  exact (insertCoordinateMap i).lipschitzWith

/-- Inserting a pure scalar direction recovers the
corresponding ambient basis vector. -/
lemma insertCoordinateMap_zero_eq_single
    {n : ℕ}
    (i : Fin (n + 1))
    (t : ℝ) :
    EuclideanSpace.insertCoordinateMap i (0, t) =
      EuclideanSpace.single i t := by
  -- Check the distinguished coordinate and the complementary coordinates separately.
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  ext j
  by_cases hj : j = i
  · subst hj
    simp [EuclideanSpace.insertCoordinateMap_apply_self, EuclideanSpace.single]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [EuclideanSpace.insertCoordinateMap_apply_succAbove, EuclideanSpace.single]

/-- Inserting a pure base-coordinate direction recovers the
corresponding ambient basis vector away from the distinguished coordinate. -/
lemma insertCoordinateMap_single_zero_eq_single_succAbove
    {n : ℕ}
    (i : Fin (n + 1))
    (j : Fin n)
    (t : ℝ) :
    EuclideanSpace.insertCoordinateMap i
        ((EuclideanSpace.single j t : EuclideanSpace ℝ (Fin n)), 0) =
      EuclideanSpace.single (i.succAbove j) t := by
  -- Check the distinguished coordinate and the complementary coordinates separately.
  apply (EuclideanSpace.equiv (Fin (n + 1)) ℝ).injective
  ext k
  by_cases hk : k = i.succAbove j
  · subst hk
    simp [EuclideanSpace.insertCoordinateMap_apply_succAbove, EuclideanSpace.single]
  · by_cases hki : k = i
    · subst hki
      simp [EuclideanSpace.insertCoordinateMap_apply_self, EuclideanSpace.single]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hki
      have hj' : j' ≠ j := by
        intro hj
        apply hk
        simp [hj]
      simp [EuclideanSpace.insertCoordinateMap_apply_succAbove, EuclideanSpace.single, hj']

end EuclideanSpace
