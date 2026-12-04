/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.EtaleProjectiveCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity.LocallyProjective.Affine

/-!
# Base change, étale neighborhoods, and affine projectivity

This module re-exports base change for scheme modules and families of opens.
Its other imports bring together the étale neighborhood and fiber setting for
relative flatness and projectivity, and the affine interface relating relative
purity to local projectivity over finitely presented algebras.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
