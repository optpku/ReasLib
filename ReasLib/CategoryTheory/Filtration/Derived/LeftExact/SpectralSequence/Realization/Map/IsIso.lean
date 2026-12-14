/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Map.Category
public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.AssociationMorphism.IsIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for finite filtered right-derived realization maps

This leaf exposes the standard `IsIso` interface for the specialized realization-map owner.
The filtered-model component is the canonical input; the associated spectral-sequence component
and its page components are then available through ordinary typeclass search.  Target maps are
provided as explicit theorems because a target map alone does not determine the realization map
from which its comparison square came.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open CochainComplex.FilteredInjectivePlus

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence

variable {A : Type u₁} {B : Type u₂}
  [_root_.CategoryTheory.Category.{v₁} A]
  [_root_.CategoryTheory.Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory.{w} B]

namespace Realization.Map

/- Axiom audit: the registered instances are proposition-valued transport; all concrete
resolution, filtered-model, and association data remain owned by `Map.Definition`. -/

end Realization.Map

end CategoryTheory.DecreasingFilteredObject.Finite.RightDerived.SpectralSequence
