/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Pullback on Picard groups of schemes

This file specializes Picard functoriality to morphisms of schemes.  Its public API is expressed
only in terms of scheme modules and `Scheme.PicardGroup`; the skeleton construction and its
representatives remain owned by the generic commutative-ringed-site Picard group.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
