/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage

/-!
# Setup for rational bridge contractions

This module re-exports the component, complementary closure, and intersection
constructions for rational bridges, together with affine morphisms, power
series, and higher direct images of modules. The local-ring setup fixes a
morphism from a proper one-dimensional scheme over a field whose global
functions are exactly the scalars. The file introduces no contraction
construction or local-ring identification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RationalBridge

section Specifications

variable {k : Type u} [Field k] {X : SchemeOverField k}
   {Y : SchemeOverField k} {c : X ⟶ Y}

end Specifications

section LocalRings

variable {k : Type u} [Field k] {X : SchemeOverField k} [h_proper : IsProper X.hom]
  (h_dimension : topologicalKrullDim X.left = 1)
  (hΓ : Function.Bijective (Scheme.Hom.globalSectionsMap X.hom))
  
   {Y : SchemeOverField k} {c : X ⟶ Y}

end LocalRings

end AlgebraicGeometry.RationalBridge
