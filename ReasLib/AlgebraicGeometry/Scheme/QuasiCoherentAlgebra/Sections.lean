/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic

/-!
# Sections of quasi-coherent algebra sheaves

This leaf supplies the section-ring and restriction maps used by affine-local
constructions on quasi-coherent algebra sheaves.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-- The ring of sections of a quasi-coherent `𝒪_S`-algebra on an open subset of `S`. -/
abbrev qcAlgebraSectionRing (A : S.QcAlgebraUnder) (U : S.Opens) : CommRingCat :=
  A.obj.right.1.obj (op U)

/-- The restriction map on the section rings of a quasi-coherent `𝒪_S`-algebra. -/
abbrev qcAlgebraSectionRestrict (A : S.QcAlgebraUnder) {U U' : S.Opens} (h : U ≤ U') :
    qcAlgebraSectionRing A U' ⟶ qcAlgebraSectionRing A U :=
  A.obj.right.1.map (homOfLE h).op

/-- The structure map from sections of `𝒪_S` to sections of a quasi-coherent algebra. -/
abbrev qcAlgebraStructureMap (A : S.QcAlgebraUnder) (U : S.Opens) :
    S.presheaf.obj (op U) ⟶ qcAlgebraSectionRing A U :=
  (InducedCategory.Hom.hom A.obj.hom).app (op U)

end AlgebraicGeometry.Scheme
