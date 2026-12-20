/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.GroupTheory.FreeAbelianGroup
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.Topology.LocallyClosed.Subsets

/-!
# Finite-support formal sums on an étale base change

Admissible pairs consist of a locally closed subscheme finite over an étale
base change together with a section supported on that locally closed subset.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)

/-- The base change scheme `X_V = X ×_Y V`. -/
abbrev baseChangeScheme : Scheme.{u} :=
  ((smallEtalePullback f).obj V).left

/-- The projection `X_V ⟶ V` from the small-étale base change. -/
abbrev baseChangeToBase : baseChangeScheme f V ⟶ V.left :=
  pullback.fst V.hom f

/-- The structure morphism `X_V ⟶ X` from the small-étale base change. -/
abbrev baseChangeToSource : baseChangeScheme f V ⟶ X :=
  ((smallEtalePullback f).obj V).hom

variable {f F V}

namespace FiniteSupportFormalSum

end FiniteSupportFormalSum

end AlgebraicGeometry.Scheme.Etale

end
