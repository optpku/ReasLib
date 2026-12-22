/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Map
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Comparison.Preadditive
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.FixedBound
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Horseshoe
public import ReasLib.Algebra.Homology.HomotopyCategory.Termwise.BoundedAbove
public import ReasLib.Algebra.Homology.HomotopyCategory.Termwise.BoundedBelow
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Below Injective Homotopy Categories

This leaf specializes the property-neutral bounded-below termwise homotopy
infrastructure from `HomotopyCategory.Termwise` to injective resolutions. It
separates the intrinsic full subcategory of termwise-injective complexes from
a noncanonical choice of resolutions and from derived-category localization
results.

## Main declarations

* `HomotopyCategory.Plus.injective` and `HomotopyCategory.Plus.Injective` are
  the injective specialization of the generic termwise category.
* `CochainComplex.InjectivePlus.toHomotopy` is its cochain-to-homotopy bridge.

The noncanonical choice and functorial realization of injective resolutions
are owned by `Injective/Resolution.lean`.

The notation `K⁺ᵢ(A)` is scoped in `CategoryTheory` and keeps the ambient
category explicit.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory

namespace HomotopyCategory.Plus

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

/-- Stacks 013W: the termwise-injective specialization of `termsIn`. -/
@[stacks 013W]
abbrev injective : ObjectProperty (HomotopyCategory.Plus 𝒜) :=
  termsIn 𝒜 (isInjective 𝒜)

/-- Stacks 013W: the bounded-below homotopy category of complexes with
injective terms. -/
@[stacks 013W]
abbrev Injective :=
  TermsIn 𝒜 (isInjective 𝒜)

namespace Injective

/-- The canonical inclusion of bounded-below injective homotopy objects into
the bounded-below homotopy category. -/
abbrev ι : Injective 𝒜 ⥤ HomotopyCategory.Plus 𝒜 :=
  TermsIn.ι 𝒜

/-- The canonical inclusion of bounded-below injective homotopy objects is
fully faithful. -/
abbrev fullyFaithfulι : (ι 𝒜).FullyFaithful :=
  TermsIn.fullyFaithfulι 𝒜

end Injective

end HomotopyCategory.Plus

/-- The scoped notation for the bounded-below homotopy category of injective
objects. -/
scoped[CategoryTheory] notation:max "K⁺" "ᵢ(" A:arg ")" =>
  HomotopyCategory.Plus.Injective A

end CategoryTheory

namespace CochainComplex

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

namespace InjectivePlus

end InjectivePlus

end CochainComplex
