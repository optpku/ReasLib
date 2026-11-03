/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.CycleGroup
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Families of cycles on fibres

This file defines the type of a family of cycles of fixed dimension on the
scheme-theoretic fibres of a morphism, together with the fibrewise relative
dimension function obtained from the residue-field structure morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The structure morphism of a scheme-theoretic fibre is locally of finite type when the
ambient morphism is. -/
instance instLocallyOfFiniteTypeFiberToSpecResidueField
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) :
    LocallyOfFiniteType (f.fiberToSpecResidueField s) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd f (S.fromSpecResidueField s)))

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- The dimension function on a scheme-theoretic fibre, obtained by pulling back the
constant-zero dimension function along the morphism to `Spec κ(s)`. -/
noncomputable abbrev fiberRelativeDimensionFunction
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (s : S) : f.fiber s → ℤ :=
  (f.fiberToSpecResidueField s).relativeDimensionFunction (fun _ ↦ 0)

end AlgebraicGeometry.Scheme.Hom
