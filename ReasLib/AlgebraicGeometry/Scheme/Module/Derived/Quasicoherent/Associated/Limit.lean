/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Associated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Topology
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Associated modules and sequential inverse limits

This file constructs the canonical comparison from the associated module of a sequential inverse
limit to the quasicoherent coreflection of the inverse limit of the associated modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Module.Associated

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DerivedQCoh.Associated

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

end Scheme.DerivedQCoh.Associated
end AlgebraicGeometry
