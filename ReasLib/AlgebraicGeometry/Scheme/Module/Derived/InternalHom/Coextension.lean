/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Coextension
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

/-!
# Derived coextension and internal Hom

This module gathers derived coextension for a change of ring sheaves on a fixed
site, derived tensor products of modules on ringed spaces, and internal Hom in
closed monoidal categories. The closed monoidal exports include the tensor–Hom
adjunction and functoriality in the two arguments of internal Hom.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open RingedSpace.ModuleDerived.KFlat
open SheafOfModules.RingedSite.DerivedCoextension

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.InternalHom

end AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
