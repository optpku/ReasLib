/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal

/-!
# K-flat complexes and affine tilde modules

This module gathers the theory of K-flat cochain complexes under extension of scalars
and isomorphisms, and the stalkwise criterion for K-flatness on ringed sites.
It also re-exports the localization descriptions of affine tilde modules on principal
opens and at stalks, together with the monoidal structures on scheme modules and
complexes of modules on ringed spaces.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace CochainComplex.IsKFlat

end CochainComplex.IsKFlat
