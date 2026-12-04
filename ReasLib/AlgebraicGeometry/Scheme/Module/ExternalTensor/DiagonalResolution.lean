/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor.Resolution
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single

/-!
# Imports for resolutions of the diagonal

This module re-exports the external tensor resolution imports and the
theory of finite locally free morphisms of schemes. It also exports
quasi-isomorphisms and complexes concentrated in a single degree.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

namespace DiagonalResolution

noncomputable section

end

end DiagonalResolution

end AlgebraicGeometry.Scheme.Modules
