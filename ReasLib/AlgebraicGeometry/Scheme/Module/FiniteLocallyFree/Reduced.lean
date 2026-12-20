/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Conditions
import ReasLib.RingTheory.Flatness.LocallyFree.Reduced

/-!
# Reduced-scheme finite local freeness criteria

On a reduced scheme, the stalkwise-freeness clause can be omitted from the finite-local-freeness
criterion.  This leaf adds exactly that reducedness refinement.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A scheme module of finite type whose named fiber-rank function is locally constant. -/
class FiniteTypeRankLocallyConstant (ℱ : X.Modules) : Prop extends
    ℱ.IsFiniteType,
    IsFiberRankLocallyConstant ℱ

end AlgebraicGeometry.Scheme.Modules
