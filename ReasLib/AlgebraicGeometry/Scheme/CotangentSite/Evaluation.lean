/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.StandardResolution
public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Sheafification
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# Evaluation on standard polynomial resolutions

Evaluation of a coefficient presheaf on the functorial standard polynomial resolution
gives a chain complex of presheaves. Degreewise sheafification and extension to integer
degrees give a cochain complex supported in nonpositive degrees.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits
open AlgebraicTopology HomologicalComplex
open scoped AlgebraicGeometry Simplicial

noncomputable section

universe u vA uA

namespace AlgebraicGeometry.Scheme.CotangentSite

variable {A : Type uA} [Category.{vA} A]

variable [Abelian A]

end AlgebraicGeometry.Scheme.CotangentSite
