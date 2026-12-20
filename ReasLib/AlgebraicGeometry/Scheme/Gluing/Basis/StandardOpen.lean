/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import ReasLib.Topology.Sheaves.Basis.Extension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Standard-open sheaf criteria on the affine-open basis

The criterion is expressed through the generic `BasisCover` and compatible
families API. Names are layered under `Scheme.AffineBasis`, keeping each
public declaration short while exposing the mathematical hierarchy.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Presheaf Opposite TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.AffineBasis

/-- An affine open regarded as an object of the affine-open basis. -/
@[stacks 0F1A "affine-open basis object"]
abbrev obj {X : Scheme.{u}} (U : X.affineOpens) : BasisOpen X.affineOpens :=
  ⟨(U : X.Opens), U.2⟩

/-- The empty affine open regarded as an object of the affine-open basis. -/
@[stacks 0F1A "empty affine-open basis object"]
abbrev emptyObj (X : Scheme.{u}) : BasisOpen X.affineOpens :=
  obj ⟨(⊥ : X.Opens), isAffineOpen_bot X⟩

/-- The empty-open part of the binary standard-open gluing condition. -/
@[stacks 0F1A "empty-open gluing condition"]
def StandardGluing.emptyCondition
    {X : Scheme.{u}} (F : (BasisOpen X.affineOpens)ᵒᵖ ⥤ Type (max u v)) : Prop :=
  Subsingleton (F.obj (op (emptyObj X))) ∧ Nonempty (F.obj (op (emptyObj X)))

namespace StandardGluing

end StandardGluing

end AlgebraicGeometry.Scheme.AffineBasis
