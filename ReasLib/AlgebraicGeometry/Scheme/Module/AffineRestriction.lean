/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Restriction
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Restriction of module sheaves to nested affine opens

For affine opens `U' ⊆ U`, the restriction of functions from `U` to `U'`
induces a map between the spectra of their section rings.
`Scheme.Modules.nestedAffinePullbackIso` identifies restriction to `U`
followed by pullback along this map with direct restriction to `U'`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Identification of pullback along `Spec` of restriction of functions on nested
affine opens with restriction along `fromSpec` of the smaller open. -/
noncomputable def nestedAffinePullbackIso {X : Scheme.{u}} {U U' : X.Opens}
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (hLE : U' ≤ U) :
    Scheme.Modules.restrictFunctor hU.fromSpec ⋙
        Scheme.Modules.pullback (Spec.map (X.presheaf.map (homOfLE hLE).op)) ≅
      Scheme.Modules.restrictFunctor hU'.fromSpec :=
  Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec)
      (Scheme.Modules.pullback (Spec.map (X.presheaf.map (homOfLE hLE).op))) ≪≫
    Scheme.Modules.pullbackComp (Spec.map (X.presheaf.map (homOfLE hLE).op))
      hU.fromSpec ≪≫
    Scheme.Modules.pullbackCongr
      (IsAffineOpen.map_fromSpec hU hU' (homOfLE hLE).op) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU'.fromSpec).symm

end AlgebraicGeometry.Scheme.Modules
