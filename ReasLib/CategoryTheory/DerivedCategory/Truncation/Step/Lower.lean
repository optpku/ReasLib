/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.ETrunc
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Successive Lower-Truncation Steps

The step from `t.truncGE n` to `t.truncGE (n + 1)` is obtained by applying
Mathlib's canonical truncation triangle at `n + 1` after `t.truncGE n`.
Its first object is the canonical degree-`n` piece, while its third object is
naturally isomorphic to the unnested lower truncation at `n + 1`.

This module keeps the triangle functorial in the derived object.  It does not
replace the degree piece by a single complex using an inverse selected from a
deferred homology-isomorphism proof; the canonical homology cospan is exposed
separately by `DerivedCategory.Truncation.Piece`.
-/

open CategoryTheory
open CategoryTheory.Pretriangulated
open DerivedCategory.TStructure

universe w v u

noncomputable section

namespace CategoryTheory.DerivedCategory.TruncGE.Step

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]
  [HasDerivedCategory.{w} 𝒜]

/-- The functorial lower-truncation step triangle in degree `n`, obtained by
applying the canonical triangle at `n + 1` to `t.truncGE n`. -/
@[stacks 08J5]
noncomputable abbrev triangle (n : ℤ) :
    DerivedCategory 𝒜 ⥤ Triangle (DerivedCategory 𝒜) :=
  t.truncGE n ⋙ t.triangleLTGE (n + 1)

/-- The nested third term of the lower-truncation step is naturally the
unnested lower truncation at `n + 1`. -/
@[stacks 08J5]
noncomputable def targetIso (n : ℤ) :
    (DerivedCategory.TStructure.t (C := 𝒜)).truncGE n ⋙
        (DerivedCategory.TStructure.t (C := 𝒜)).truncGE (n + 1) ≅
      (DerivedCategory.TStructure.t (C := 𝒜)).truncGE (n + 1) :=
  ((DerivedCategory.TStructure.t (C := 𝒜)).eTruncGEIsoGEGE
    (n : EInt) ((n + 1 : ℤ) : EInt)
    (WithBotTop.coe_le_coe.mpr
      (le_add_of_nonneg_right zero_le_one))).symm

end CategoryTheory.DerivedCategory.TruncGE.Step

end
