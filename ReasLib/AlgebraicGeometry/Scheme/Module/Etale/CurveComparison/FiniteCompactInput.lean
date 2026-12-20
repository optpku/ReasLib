/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualHomology
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Finite discrete left coefficients for continuous residual homology

Keep the original module and group action, with their finite discrete topology.
The right-coefficient resolution is used at `R = Λᵐᵒᵖ`, so its input has left
`Λᵐᵒᵖᵐᵒᵖ` coefficients.  Restriction along the canonical double-opposite ring
equivalence changes only the spelling of scalars, never left into right action.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace FiniteCompactInput

variable {Λ Γ : Type u} [Ring Λ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

/-- The original finite module, equipped with the discrete compact Hausdorff topology. -/
def compactModule (V : ModuleCat.{u} Λ) [Finite V] : NoncommCompactModule Λ :=
  -- Local instance justification (defeq pin): This constructor equips the original finite module carrier with the specified discrete topology.
  letI : TopologicalSpace V := ⊥
  -- Local instance justification (defeq pin): The preceding topology is definitionally discrete, as required by this constructor's continuity fields.
  letI : DiscreteTopology V := ⟨rfl⟩
  { toModule := V
    scalarContinuous := ⟨fun _ ↦ continuous_of_discreteTopology⟩ }

/-- The original linear action, now continuous on the finite discrete carrier. -/
def compactAction (M : DiscreteModuleCat Λ Γ) [Finite M.obj.V] :
    Action (NoncommCompactModule Λ) Γ where
  V := compactModule M.obj.V
  ρ :=
    { toFun := fun γ ↦ End.of <|
        { toLinearMap := (M.obj.ρ γ).asHom.hom
          cont := by
            -- Local instance justification (defeq pin): compactModule fixes the discrete topology on this same carrier; this proof uses that exact instance.
            letI : DiscreteTopology (compactModule M.obj.V).toModule := ⟨rfl⟩
            exact continuous_of_discreteTopology }
      map_one' := by
        apply End.ext
        apply ContinuousLinearMap.ext
        intro x
        change (M.obj.ρ 1).asHom.hom x = x
        rw [map_one]
        rfl
      map_mul' := by
        intro γ δ
        apply End.ext
        apply ContinuousLinearMap.ext
        intro x
        change (M.obj.ρ (γ * δ)).asHom.hom x = (M.obj.ρ γ).asHom.hom ((M.obj.ρ δ).asHom.hom x)
        rw [map_mul]
        rfl }

/-- Restrict along `(opOp Λ).symm`, so double-op scalars act by the original left action. -/
def doubleOpDiscrete (M : DiscreteModuleCat Λ Γ) : DiscreteModuleCat Λᵐᵒᵖᵐᵒᵖ Γ :=
  ⟨((ModuleCat.restrictScalars (RingEquiv.opOp Λ).symm.toRingHom).mapAction Γ).obj M.obj,
    by
      intro m
      exact M.property m⟩

end FiniteCompactInput
