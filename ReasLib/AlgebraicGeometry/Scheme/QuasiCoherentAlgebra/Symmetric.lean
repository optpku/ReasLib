/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SymmetricAlgebra.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricAlgebra.Properties
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.Symmetric
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Basic

/-!
# Symmetric algebras of quasi-coherent module sheaves

This file packages the symmetric algebra of a quasi-coherent module sheaf as an explicit
quasi-coherent algebra over the structure sheaf of a scheme.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SymmetricAlgebra

variable {S : Scheme.{u}} (ℱ : S.Modules) [ℱ.IsQuasicoherent]

end AlgebraicGeometry.Scheme.SymmetricAlgebra
