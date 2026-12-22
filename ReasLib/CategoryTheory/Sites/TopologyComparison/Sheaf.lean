/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek
public import ReasLib.CategoryTheory.Sites.Over.Adjunction
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousLeftAdjoint
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Functor.Exactness.Composition
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Sheaf functors for a comparison of topologies

For `τ' ≤ τ`, this leaf owns the identity-site direct and inverse image functors between the
localized sheaf categories.  The underlying topology comparison is independent of any chapter;
derived-category constructions can import this leaf and build their own bounded or unbounded
derived models on top of the canonical functors.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

section PullbackSupport

variable {A : Type w} [Category A]

/-- Reusable notation for the inverse image in a comparison `τ' ≤ τ` on the slice over `X`. -/
scoped[GrothendieckTopology] notation "ε[" hle "]_(" X ")⁻¹" =>
  GrothendieckTopology.comparisonTopologyPullback _ hle X

section Relocalization

variable {A : Type w} [Category A]

end Relocalization

end PullbackSupport

section Abelian

variable {A : Type w} [Category A]

end Abelian

/- The comparison `Iso` has explicit Lan and sheafification components.  Its reported `sorryAx`
comes from inherited Prop-valued continuity and sheafification laws. -/

end CategoryTheory.GrothendieckTopology
