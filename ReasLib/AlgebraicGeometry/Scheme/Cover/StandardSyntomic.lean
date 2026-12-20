/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSyntomic.Basic

/-!
# Standard syntomic covering families

Finite affine standard syntomic charts are retained as concrete data so that
refinement and pointwise applications do not have to unpack a generic cover.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- The finite affine family underlying a standard syntomic covering. -/
def StandardSyntomicCovering.toAffineFamily
    {T : Scheme.{u}} [IsAffine T] (𝒰 : StandardSyntomicCovering T) :
    AffineFamilyOver T where
  n := 𝒰.n
  U := 𝒰.U
  map := 𝒰.map
  isAffine := 𝒰.isAffine

end AlgebraicGeometry
