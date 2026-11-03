/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.Homotopy.Whisker
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.AlternatingCoface
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Comparison
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Cosimplicial homotopies on normalized cochains

Normalized cochains carry product-free cosimplicial homotopies to chain homotopies.  This is the
abelian, quotient-defined companion to the preadditive alternating-coface result.

@stack 01A0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {U V : CosimplicialObject A} {a b : U ⟶ V}

namespace homotopyRel.normalizedCochain

end homotopyRel.normalizedCochain

namespace normalizedCochainComplex

end normalizedCochainComplex

namespace DeltaOneHomotopy

namespace normalizedCochain

end normalizedCochain

end DeltaOneHomotopy

section Canonical

namespace homotopyRel.degenerate.normalized

end homotopyRel.degenerate.normalized

namespace DeltaOneHomotopy.degenerate

end DeltaOneHomotopy.degenerate

namespace DeltaOneHomotopy.degenerate.normalized

end DeltaOneHomotopy.degenerate.normalized

namespace DeltaOneHomotopic.degenerate

end DeltaOneHomotopic.degenerate

namespace Homotopic.degenerate

end Homotopic.degenerate

end Canonical

end CategoryTheory.CosimplicialObject
