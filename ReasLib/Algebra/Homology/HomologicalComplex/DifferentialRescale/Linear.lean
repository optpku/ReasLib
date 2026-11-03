/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import ReasLib.CategoryTheory.Center.Linear

/-!
# Linear scalar specializations of differential rescaling

The shape-generic rescaling API is expressed using the categorical center.  This leaf supplies
the canonical bridge for a linear category: a scalar family is sent to its central natural
endomorphism, and all object, map, and functor constructions are inherited from `Rescale`.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w t

namespace CategoryTheory.HomologicalComplex.Rescale

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable {ι : Type t} {c : ComplexShape ι}

namespace ofLinear

end ofLinear

namespace ofLinear

end ofLinear

end CategoryTheory.HomologicalComplex.Rescale
