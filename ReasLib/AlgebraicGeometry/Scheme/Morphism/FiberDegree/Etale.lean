/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.FieldValuedPoint

/-!
# Fibre-degree bounds for étale morphisms

This file characterizes uniform fibre-degree bounds for étale morphisms using
the cardinalities of field-valued pullbacks and separably closed fibres.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry
namespace Scheme.Hom

end Scheme.Hom
end AlgebraicGeometry
