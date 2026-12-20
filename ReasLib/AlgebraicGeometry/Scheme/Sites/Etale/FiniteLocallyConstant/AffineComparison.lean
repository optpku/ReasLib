/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantFiniteRepresentation

/-!
# Affine representation compared with its supplied finite constant charts

The actual intrinsic function-ring coordinates identify an affine representation on a
constant chart with its finite product spectrum. Native base-change pullbacks lift a map
to the descended representation into each of these explicit local models.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteLocallyConstant

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [Sheaf.IsFiniteLocallyConstant F]

variable {U V : X.Etale} [IsAffine U.left] (f : V ⟶ U)

/-- The fixed finite affine cover pulls back to a real covering sieve on any test object. -/
theorem pulledCharts_covering :
    Sieve.ofArrows (fun i : finiteAffineIndex F U ↦ pullback f (selectedChartMap F U i))
      (fun i ↦ pullback.fst f (selectedChartMap F U i)) ∈ X.smallEtaleTopology V := by
  rw [Sieve.ofArrows_eq_pullback_of_isPullback (selectedChartMap F U)
    (fun i ↦ IsPullback.of_hasPullback f (selectedChartMap F U i))]
  apply X.smallEtaleTopology.pullback_stable f
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (selectedChartMap F U)).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, y, hy⟩ := (finiteAffineCover F U).cover x
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
