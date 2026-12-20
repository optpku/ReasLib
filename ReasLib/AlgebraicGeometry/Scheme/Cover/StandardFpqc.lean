/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardFpqc.Presentation

/-!
# Standard fpqc covering families

Finite affine flat chart families are explicit data for fpqc refinements.  The
module supplies direct computational projections to both the flat and fpqc
covering interfaces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SemiRepresentableFamily.Over

universe u

namespace AlgebraicGeometry

/-- The underlying finite chart family of a standard fpqc cover, viewed as a
canonical cover for the flat precoverage. -/
def StandardFpqcCover.toFlatCover {T : Scheme.{u}} (𝒰 : StandardFpqcCover T) :
    Scheme.Cover (Scheme.precoverage (fun {_ _} f ↦ Flat f)) T :=
  Scheme.Cover.mkOfCovers (Fin 𝒰.n) 𝒰.U 𝒰.map 𝒰.cover 𝒰.flat

/-- The fixed-target family underlying a standard fpqc cover. -/
abbrev StandardFpqcCover.toOverFamily {T : Scheme.{u}}
    (𝒰 : StandardFpqcCover T) : SemiRepresentableFamily.Over T :=
  ofArrows 𝒰.U 𝒰.map

end AlgebraicGeometry
