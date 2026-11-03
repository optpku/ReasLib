/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Resolution.Hom
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exact functors and derived Hom computed by K-injective targets

This leaf isolates the functorial part of the K-injective Hom-complex comparison.  A source
complex is sent through an additive functor preserving finite limits and finite colimits; when the
image of the target is K-injective, degree-zero Hom-complex cohomology computes morphisms between
the images in the derived categories.  Geometric specializations, such as restriction to an
open object of a ringed site, belong in their own leaves.
-/

open CategoryTheory CategoryTheory.Limits ComplexShape DerivedCategory

noncomputable section

universe wA wB vA vB uA uB

namespace CochainComplex.Resolution

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

end CochainComplex.Resolution
