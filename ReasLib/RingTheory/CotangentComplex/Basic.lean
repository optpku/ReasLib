/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# André-Quillen cotangent complexes of commutative ring maps

The algebra-level cotangent complex `L_{B/A}` of an object of `Under A`,
obtained from the standard polynomial resolution, the relative Kähler differentials of each
standard term, extension of scalars along the augmentation, and the alternating-face cochain
complex.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicTopology
open HomologicalComplex
open scoped Simplicial ZeroObject

noncomputable section

universe u

namespace CategoryTheory.CommRingCat.Under.CotangentComplex

end CategoryTheory.CommRingCat.Under.CotangentComplex

namespace RingHom

end RingHom

namespace Algebra

end Algebra
