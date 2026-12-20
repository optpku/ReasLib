/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits

/-!
# Purity for finite étale covers of a punctured spectrum

For a local ring `A`, `HasPurity A` means that every finite étale cover of the complement
of the closed point of `Spec A` is isomorphic, over that open subscheme, to the restriction
of a finite étale cover of `Spec A`. This is expressed as essential surjectivity of base
change along the open immersion.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

/-- A local ring is pure when finite étale covers of its punctured spectrum
extend essentially surjectively over its spectrum. -/
abbrev HasPurity (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  (Scheme.finiteEtaleBaseChange (puncturedOpen A).ι).EssSurj

end AlgebraicGeometry.PuncturedSpectrum
