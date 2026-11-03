/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme.DualNumber.Ideal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.FlatLift.Classification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import Mathlib.Algebra.Homology.Single

/-! # Infinitesimal automorphisms and tangent classes of schemes via cotangent extensions -/

@[expose] public section

-- Local declaration justification (module visibility): the explicit comparisons and
-- their types use private coefficient transport and underlying-map definitions.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Functor Limits
open Functor.Fiber ArtinianLocalAlgCat
open AlgebraicGeometry.Scheme.Thickening
open AlgebraicGeometry.Scheme.Thickening.FlatLift
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open scoped AlgebraicGeometry DerivedExt DualNumber

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace FlatSchemeCat

end FlatSchemeCat
