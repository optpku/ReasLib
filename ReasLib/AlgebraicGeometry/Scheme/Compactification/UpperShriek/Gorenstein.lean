/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Gorenstein.Locus

/-!
# Upper shriek and Gorenstein loci

This module re-exports the Gorenstein locus of a scheme morphism, the
subset of source points where the morphism is Gorenstein. It also exposes
upper shriek in the setting of scheme fibers, derived pullback for
complexes with quasi-coherent cohomology, and invertible complexes on
ringed spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Scheme.Hom TopologicalSpace
open Scheme.Compactification

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme
namespace Compactification.Of.UpperShriek

end Compactification.Of.UpperShriek

namespace Hom

end Hom
end AlgebraicGeometry.Scheme
