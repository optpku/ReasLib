/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.DifferentialGraded
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.SpectralSequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.CategoryTheory.Homology.SpectralSequence.PageOneRow

/-!
# Imports for the Gauss–Manin connection

This module re-exports the differential graded and spectral sequence setting
for relative de Rham theory. It brings in differential graded modules and
the construction of a cochain complex from a fixed row of the first page of a
cohomological spectral sequence, whose first differential preserves that row.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.DerivedCategory
open SheafOfModules.RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Modules.Kunneth

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

-- Local instance justification (defeq pin): the exact-tensor homology comparison must use the same ringed-site derived-category owner as `relativePageOneTerm`.

section

variable {X Y S : Scheme.{u}}
variable {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S} {sq : CommSq f a b (𝟙 S)}
variable [QuasiCompact f] [QuasiSeparated f] [Smooth f]

end

end AlgebraicGeometry.Scheme.DeRham
