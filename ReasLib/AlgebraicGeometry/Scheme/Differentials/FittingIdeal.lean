/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalGeneration

/-!
# Fitting ideal sheaves of relative differentials

The Fitting ideal sheaves of relative differentials commute with arbitrary base change for
locally finite type morphisms of schemes.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The Kähler different of a locally finite type morphism is the zeroth Fitting ideal sheaf
of its relative differentials. -/
def kaehlerDifferent {Y X : Scheme.{u}} (f : Y ⟶ X) [LocallyOfFiniteType f] :
    Y.IdealSheafData :=
  Scheme.fittingIdealSheaf (Ω[f.toShHom]) 0

/-- The closed subscheme of the base-changed Kähler different maps to the pullback of the
original Kähler different via the canonical ideal-sheaf pullback comparison. -/
noncomputable def fittingIdealSheaf_differentials_baseChangeComparison
    {Y Y' X X' : Scheme.{u}} (f : Y ⟶ X) [LocallyOfFiniteType f]
    (g : X' ⟶ X) (g' : Y' ⟶ Y) (f' : Y' ⟶ X')
    (h : (Scheme.fittingIdealSheaf (Ω[f.toShHom]) 0).comap g' =
      Scheme.fittingIdealSheaf (Ω[f'.toShHom]) 0) :
    (Scheme.fittingIdealSheaf (Ω[f'.toShHom]) 0).subscheme ⟶
      pullback g' (Scheme.fittingIdealSheaf (Ω[f.toShHom]) 0).subschemeι :=
  eqToHom (congrArg (fun J : Y'.IdealSheafData ↦ J.subscheme) h.symm) ≫
    (Scheme.IdealSheafData.comapIso (Scheme.fittingIdealSheaf (Ω[f.toShHom]) 0) g').hom

end AlgebraicGeometry.Scheme.Hom
