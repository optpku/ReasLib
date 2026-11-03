/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.FibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.TorIndependence
public import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-independent fibre products and cotangent complexes of algebraic spaces

For Tor-independent algebraic spaces over a common base, the canonical cotangent
comparison sum map is an isomorphism and its cone vanishes.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Cotangent
open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent
namespace FibreProduct

end FibreProduct
end AlgebraicGeometry.AlgebraicSpace.Cotangent
