/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.LocalCohomology.FundamentalClass
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Sequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable

/-!
# Algebraic forms for the closed-immersion Gysin construction

For a ring map `g : A ⟶ B`, `Gysin.algebraicFormToExterior` maps a presented
relative de Rham form of degree `p` to the `p`th exterior power of the module
of Kähler differentials. In degrees zero and one it uses the canonical
identifications with the coefficient ring and the module of differentials.
The comparison belongs to the setting for constructing Gysin maps along
closed immersions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  Opposite RingedSpace RingedSpace.Hom Scheme.Hom SheafOfModules.RingedSite
open SheafOfModules.RingedSite.ExteriorAlgebra
  SheafOfModules.RingedSite.ExteriorPower
  Scheme.Hom.LocalCohomology
  Scheme.Hom.LocalCohomology.EquationPresentation
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.DeRham.Gysin

variable {Z X S : Scheme.{u}}

/-- The presented algebraic form maps to its standard exterior-power realization. -/
noncomputable def algebraicFormToExterior {A B : CommRingCat.{u}} (g : A ⟶ B) (p : ℕ) :
    CommRingCat.DeRham.form g p ⟶
      (CommRingCat.KaehlerDifferential g).exteriorPower p :=
  -- Local instance justification (defeq pin): both comparisons must use the algebra structure canonically induced by `g`.
  letI := g.hom.toAlgebra
  match p with
  | 0 =>
      KaehlerDifferential.DeRham.toExterior A B 0 ≫
        (ModuleCat.exteriorPower.iso₀ (CommRingCat.KaehlerDifferential g)).inv
  | 1 =>
      KaehlerDifferential.DeRham.toExterior A B 1 ≫
        (ModuleCat.exteriorPower.iso₁ (CommRingCat.KaehlerDifferential g)).inv
  | p + 2 => KaehlerDifferential.DeRham.toExterior A B (p + 2)

end Scheme.DeRham.Gysin
end AlgebraicGeometry

end
