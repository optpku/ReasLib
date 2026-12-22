/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Ext groups for abelian étale sheaves

The category of abelian sheaves on the small étale site of a scheme in universe `u`
has Ext groups in universe `u + 1`. This instance makes the standard Ext construction
available in the setting of topological invariance of étale cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Abelian sheaves on a small étale site have Ext groups in the standard
universe one level above the universe of the scheme. -/
instance smallEtaleAbelianSheaf_hasExt (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  HasExt.standard _

-- Local declaration justification (metaprogramming implementation): the private comparison
-- must be exposed for use in the public restriction map under Lean's module system.

-- Local declaration justification (metaprogramming implementation): public module elaboration
-- needs access to the private constant-integer comparison in this exposed definition's body.

end AlgebraicGeometry.Scheme
