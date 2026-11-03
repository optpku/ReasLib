/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap50.Lemma_50_3_5_DerivedDeRham
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeSpectralSequence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape
open DerivedCategory.DerivedTensor
open DerivedCategory.DerivedTensor.Bifunctor
open FilteredComplex.Cohomology.Convergence
open SheafOfModules.RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Modules.Kunneth

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/- Lemma 50.12.1: for a quasi-compact, quasi-separated, smooth morphism
`f : X ⟶ Y` over `S`, there is a bounded spectral sequence with
`E₁^{p,q} = H^q(Ω^p_{Y/S} ⊗ᴸ_{𝒪_Y} Rf_* Ω^•_{X/Y})` converging to
`R^{p+q}f_* Ω^•_{X/S}`. -/

end AlgebraicGeometry.Scheme.DeRham
