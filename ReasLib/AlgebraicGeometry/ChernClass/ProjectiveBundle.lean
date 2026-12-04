/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Data.Fin.Rev
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Basic

/-!
# Projective bundle imports for Chern class theory

This module re-exports finite locally free rank predicates and the
projective bundle models used in Chern class theory. The projective bundle
interface describes the universal property in terms of compatible
isomorphism classes of invertible quotients.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v w x

namespace AlgebraicGeometry.ChernClass

namespace ProjectiveBundleContext

variable {C : Type u} [Category.{v} C] (toScheme : C ⥤ Scheme.{w})
  (A : Cᵒᵖ ⥤ RingCat.{x}) (X P : C) (E : (toScheme.obj X).Modules) (r : ℕ)
  [Scheme.Modules.IsFiniteLocallyFreeOfRank r E] (p : P ⟶ X)

end ProjectiveBundleContext

end AlgebraicGeometry.ChernClass
