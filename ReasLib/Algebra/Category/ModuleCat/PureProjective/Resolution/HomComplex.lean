/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module

/-!
# Pure projective resolutions as cochain complexes

To use a pure projective resolution in a Hom complex, place its term in chain degree
`n` in cochain degree `-n` and put zero in positive degrees. The chain differential
then raises cochain degree by one.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace ModuleCat.PureProjectiveResolution

variable {A : Type u} [CommRing A]
variable {M : ModuleCat.{v} A}

/-- The integer-indexed cochain complex obtained by extending a pure projective resolution. -/
noncomputable def cochainComplex (P : ModuleCat.PureProjectiveResolution M) :
    CochainComplex (ModuleCat.{v} A) ℤ :=
  P.complex.extend ComplexShape.embeddingDownNat

end ModuleCat.PureProjectiveResolution
