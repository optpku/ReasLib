/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization
public import ReasLib.RingTheory.ReesAlgebra.Grading.Decomposition

/-!
# Blowups as relative projective spectra

This file packages the Rees graded-algebra presentation of a blowup.  Besides identifying the
nonnegative graded pieces with powers of the center ideal sheaf, the presentation records that
the graded unit and multiplication are the canonical operations after inclusion in the
structure sheaf.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

variable {X X' : Scheme.{u}} {I : X.IdealSheafData}

namespace Scheme.Hom

namespace ReesPresentation

/-- The map induced on top sections after restricting a module morphism along an open
immersion. -/
noncomputable abbrev restrictedMapOnTop
    {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
    {M N : Z.Modules} (g : M ⟶ N) :
    Γ(Scheme.Modules.restrict M j, ⊤) → Γ(Scheme.Modules.restrict N j, ⊤) :=
  fun s ↦ (((Scheme.Modules.restrictFunctor j).map g).val.app (Opposite.op ⊤)).hom s

end ReesPresentation

namespace ReesPresentation

end ReesPresentation

end Scheme.Hom

namespace Blowup

end Blowup

end

end AlgebraicGeometry
