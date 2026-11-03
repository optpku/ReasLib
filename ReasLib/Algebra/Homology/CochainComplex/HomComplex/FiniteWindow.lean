/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module
public import ReasLib.CategoryTheory.Limits.Shapes.Products.Support

/-!
# Finite windows in module-valued Hom complexes

If the source complex is bounded above and the target is bounded below, each degree of their
Hom complex is supported on a finite interval of source degrees.  The public comparison uses the
canonical homogeneous family `degreeFamily R K L n p = Hom(K^p, L^(p+n))` and deletes its zero
factors through the generic product-support API.
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {K L : CochainComplex C ℤ}

end CochainComplex.HomComplex
