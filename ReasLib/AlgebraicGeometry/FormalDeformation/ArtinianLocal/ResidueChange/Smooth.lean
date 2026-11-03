/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.ResidueChange.Cofibered

/-!
# Smoothness after change of residue field

A smooth morphism of categories cofibered in groupoids over `C_{Λ, k}` remains
smooth after reindexing along a finite residue-field extension `k → l`.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v w

namespace ArtinianLocalAlgCat

variable (Λ k l : Type u) [CommRing Λ] [IsNoetherianRing Λ]
  [Field k] [Algebra Λ k] [Module.Finite Λ k]
  [Field l] [Algebra Λ l] [Module.Finite Λ l]
  [Algebra k l] [IsScalarTower Λ k l] [Module.Finite k l]
variable {F G : Type v} [Category.{w} F] [Category.{w} G]

noncomputable section

end

end ArtinianLocalAlgCat
