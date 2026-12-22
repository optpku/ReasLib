/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.Topology.Specialization.Dimension

@[expose] public section

/-!
# Setups for localized Chern classes

This file records the perfect derived-module setup used to define localized Chern classes.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/-- The two alternatives for the restriction of a localized-Chern input away from its center. -/
structure RestrictionBehavior where
  /-- Whether the restriction satisfies the pointwise rank bound rather than vanishing. -/
  isRankBound : Bool

namespace RestrictionBehavior

/-- The behavior in which the restriction vanishes. -/
def vanishing : RestrictionBehavior := ⟨false⟩

/-- The behavior in which the restriction has pointwise rank less than the given bound. -/
def rankBound : RestrictionBehavior := ⟨true⟩

end RestrictionBehavior

namespace Situation

end Situation

end AlgebraicGeometry.LocalizedChern
