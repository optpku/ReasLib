/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily

/-!
# Associated cycle families of closed subschemes

This file associates to a closed subscheme of bounded fibre dimension the family
of `r`-cycles on the scheme-theoretic fibres given by the associated cycle of
each fibre.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

/-- The inverse image of a closed subscheme in the scheme-theoretic fibre over `s`. -/
noncomputable def fiberClosedSubscheme (f : X ⟶ S) (Z : X.IdealSheafData) (s : S) :
    (f.fiber s).IdealSheafData :=
  Z.comap (f.fiberι s)

/-- The inverse image of `Z` in `X_s` is isomorphic to the scheme-theoretic fibre of
`Z ⟶ S` at `s`. -/
noncomputable def fiberClosedSubschemeIso (f : X ⟶ S) (Z : X.IdealSheafData) (s : S) :
    (f.fiberClosedSubscheme Z s).subscheme ≅ (Z.subschemeι ≫ f).fiber s :=
  Z.comapIso (f.fiberι s) ≪≫
    pullbackSymmetry (f.fiberι s) Z.subschemeι ≪≫
    pullbackRightPullbackFstIso f (S.fromSpecResidueField s) Z.subschemeι

/-- The fibrewise bound `dim(Z_s) ≤ r` on a closed subscheme. -/
def fiberClosedSubschemeDimensionLE (f : X ⟶ S) (Z : X.IdealSheafData) (r : ℕ) : Prop :=
  ∀ s : S, topologicalKrullDim (f.fiberClosedSubscheme Z s).subscheme ≤ (r : WithBot ℕ∞)

end AlgebraicGeometry.Scheme.Hom
