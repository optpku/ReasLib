/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Tactic.CrossRefAttribute

/-!
# Unbounded derived pushforward from an open subspace

Direct image is evaluated on the specified K-injective replacement, then localized.
The adjunction maps descend the ordinary cochain adjunction and the actual augmentation.
Exact restriction supplies its native computation isomorphism. The inverse counit
uses the ordinary section-restriction inverse and the forward augmentation.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory TopologicalSpace ComplexShape
noncomputable section
universe u
namespace AlgebraicGeometry.RingedSpace
variable {X : RingedSpace.{u}}

namespace OpenSubspace.Pushforward

end OpenSubspace.Pushforward
end AlgebraicGeometry.RingedSpace
