/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.RelativeDualizing.Bounds
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

/-!
# Fiber dimension and bounds for upper shriek

This module re-exports the upper shriek theory of fiber dimension, residue
field maps of scheme morphisms, and bounds for relative dualizing
complexes over rings. It also exposes Serre's depth and regularity
conditions for use with those dimension and finiteness questions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Compactification
namespace Of
namespace UpperShriek

end UpperShriek
end Of
end Compactification
end Scheme
end AlgebraicGeometry
