/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Chow.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.BaseChange.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor

/-! # Restriction of Fourier–Mukai complexes along derived Chow presentations -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.DerivedCategory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open DerivedTensor.Bifunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
-- The public comparison retains private implementations of its canonical composition maps.
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedChowPresentation

variable {A : Type u} [CommRing A]
  {X : AlgebraicSpace (Spec (CommRingCat.of A))}
   
  {x : Points X}

end AlgebraicGeometry.AlgebraicSpace.DerivedChowPresentation

