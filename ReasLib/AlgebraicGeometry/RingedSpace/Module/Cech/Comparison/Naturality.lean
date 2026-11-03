/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap.Linear.Bundled
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Pushforward.Bounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of module Cech comparisons

For a morphism `f : X ⟶ Y`, both vertical arrows in the comparison square are canonical and
`Γ(Y, 𝒪_Y)`-linear.  The Cech map uses a bundled refinement of the inverse-image cover, while the
global-sections map restricts the `Γ(X, 𝒪_X)`-action along
`Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`.  Thus the canonical ambient category is
`D⁺(ModuleCat (globalSectionsRing Y))`.

The horizontal arrows are coefficient-natural comparison choices asserted by Tag 01FD.  Their
normalization is recorded as a degree-zero invertibility certificate.  The naturality is part of
the datum itself; the certificate is deliberately weaker than a claim of uniqueness or of
invertibility in every degree.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.Comparison

variable {X Y : RingedSpace.{u}}

namespace TargetComparison

end TargetComparison

namespace FMapSquare

end FMapSquare

end AlgebraicGeometry.RingedSpace.ModuleCech.Comparison
