/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Sites
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Counit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.LowerShriek

/-!
# Quasi-coherent comparison for the lisse-étale and flat-fppf sites

Inverse image and module lower shriek give equivalences on quasi-coherent
modules of an algebraic stack. On locally quasi-coherent modules with flat
base change, their composite is the quasi-coherent coreflector.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleModuleInverseImage

end lisseEtaleModuleInverseImage

namespace lisseEtaleModuleLowerShriek

end lisseEtaleModuleLowerShriek

namespace flatFppfModuleInverseImage

end flatFppfModuleInverseImage

namespace flatFppfModuleLowerShriek

end flatFppfModuleLowerShriek

end AlgebraicGeometry.AlgebraicStack
