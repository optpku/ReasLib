/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc


/-!
# Imports for descent of finite presentation

This module re-exports quasicoherent sheaves of modules, pullback of modules on
algebraic spaces, and fpqc covering families of algebraic spaces. These provide
the setting for studying whether finite presentation can be checked after
pullback along an fpqc cover.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Modules
namespace IsFinitePresentation

end IsFinitePresentation
end AlgebraicGeometry.AlgebraicSpace.Modules
