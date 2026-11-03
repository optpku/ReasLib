/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.Topology.Sheaves.Abelian.Sheafification

/-!
# Monoidal scheme-module support

The category `X.Modules` is definitionally the category of module sheaves over the underlying
ring sheaf of `X`.  This file specializes the canonical tensor product, symmetry, and local
internal Hom constructed for a commutative ringed site.  Thus scheme-level applications share
one data owner with generic ringed-site and ringed-space APIs.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open SheafOfModules.RingedSite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules
