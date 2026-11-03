/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Length
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic.MultiTwist
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Twist
public import ReasLib.AlgebraicGeometry.Scheme.Topology.MinimalSpecialization

/-!
# Top-dimensional component contributions to Euler characteristics

This file records the difference between the Euler characteristic of a twisted coherent module
and the stalk-length-weighted Euler characteristics of its top-dimensional support components.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k]
variable {X : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
variable (ℱ : X.Modules) [ℱ.IsCoherent]
variable {r : ℕ} (L : Fin r → X.Modules) 

end AlgebraicGeometry.Scheme.Modules
