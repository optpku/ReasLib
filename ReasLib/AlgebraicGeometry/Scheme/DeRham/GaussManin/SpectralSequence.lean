/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.RelativeSpectralSequence
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.Scheme.Modules.Kunneth
open FilteredComplex.Cohomology.Convergence
open SheafOfModules.RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

-- Local instance justification (defeq pin): the exact-tensor homology comparison must use the same ringed-site derived-category owner as `relativePageOneTerm`.

section

variable {X Y S : Scheme.{u}} {f : X ⟶ Y} {b : Y ⟶ S}

end

namespace RelativeSpectralSequence

namespace CupWedge

end CupWedge
end RelativeSpectralSequence

namespace RelativeSpectralSequence

end RelativeSpectralSequence

end AlgebraicGeometry.Scheme.DeRham
