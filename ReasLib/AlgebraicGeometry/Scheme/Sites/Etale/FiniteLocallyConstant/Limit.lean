/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Limit

/-!
# Inverse-system descent tools for finite locally constant étale sheaves

This module re-exports the comparison between small étale inverse image
along a cone projection and inverse image computed through a later stage.
It also exposes the general filtered descent condition for a sheaf
property, covering descent of objects, morphisms, and equality of
parallel morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Etale.FiniteLocallyConstant

end AlgebraicGeometry.Scheme.Etale.FiniteLocallyConstant
