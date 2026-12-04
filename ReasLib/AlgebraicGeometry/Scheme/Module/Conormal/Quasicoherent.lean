/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.QuasiCoherentAlgebra.Symmetric
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Conormal sheaves and quasi-coherent modules

This module re-exports the conormal sheaf of a scheme morphism and its comparison maps,
together with the symmetric algebra construction for quasi-coherent module sheaves.
It also exposes the immersion API and the general notion of quasi-coherence for
module sheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Z X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
