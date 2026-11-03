/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution
public import ReasLib.Algebra.Homology.DerivedCategory.KProjective.Bounded
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointwise Computation by Bounded-Above K-Projectives

This leaf exposes the proposition-valued `K⁻` computation API. Unlike the unbounded
`Functor.KProjective` leaf, it deliberately does not choose inverse morphisms through the
currently deferred bounded localization-model proof.
-/

open CategoryTheory Limits ComplexShape

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.KProjective.Bounded

variable {𝒜 : Type u₁} {𝒟 : Type u₂}
  [Category.{v₁} 𝒜] [Abelian 𝒜] [Category.{v₂} 𝒟]

end CategoryTheory.Functor.KProjective.Bounded
