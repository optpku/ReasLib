/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.AtPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Differentials

/-!
# Local criteria for smooth morphisms

This module gives pointwise criteria for smoothness in terms of flatness of the stalk map,
generators of relative differentials, standard-smooth affine charts, and Jacobian presentations.
-/

@[expose] public section

open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The stalk map is flat and the fibre is smooth at the point induced by the source point. -/
def flatStalkMapAndSmoothFiberAt
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  (f.stalkMap x).hom.Flat ∧
    (f.fiberToSpecResidueField (f x)).SmoothAt (f.asFiber x)

/-- There are compatible affine neighbourhoods of a point and its image on which the restricted
morphism is standard smooth. -/
def existsAffineOpenStandardSmoothAt
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
    ∃ V : S.affineOpens,
      ∃ e : (U : X.Opens) ≤ f ⁻¹ᵁ (V : S.Opens),
        StandardSmooth (f.resLE V U e)

/-- There are compatible affine neighbourhoods carrying a finite presentation whose selected
square Jacobian determinant avoids the prime corresponding to the given point. -/
def existsAffineOpenJacobianPresentationAt
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.affineOpens, ∃ hxU : x ∈ (U : X.Opens),
    ∃ V : S.affineOpens,
      ∃ e : (U : X.Opens) ≤ f ⁻¹ᵁ (V : S.Opens),
        ∃ n c : ℕ,
          ∃ P : Algebra.PreSubmersivePresentation
              Γ(S, (V : S.Opens))
              (f.sectionsAlg (V : S.Opens) (U : X.Opens) e) (Fin n) (Fin c),
            P.jacobian ∉ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal

end AlgebraicGeometry.Scheme.Hom
