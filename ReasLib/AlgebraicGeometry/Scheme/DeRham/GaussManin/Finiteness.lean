/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.GaussManin.SpectralSequence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Imports for Gauss–Manin finiteness

This module brings together the Gauss–Manin spectral sequence setting,
proper morphisms of schemes, and finite locally free sheaves of modules.
Finite local freeness means that the sheaf admits local bases of finite size.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry.Scheme.Modules.Kunneth
open SheafOfModules SheafOfModules.RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham
