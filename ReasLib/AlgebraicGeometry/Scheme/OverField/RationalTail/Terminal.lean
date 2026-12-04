/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail.Chain
public import ReasLib.AlgebraicGeometry.Scheme.OverField.DualizingSemiampleness
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over

/-!
# Tools for terminal stages of rational tail contraction

This module re-exports the rational tail and quiver path tools used in the
contraction-chain setup. It also exposes the tools for studying semiampleness
of dualizing sheaves on curves and for pulling schemes back along field
extensions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
open Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section

universe u

namespace AlgebraicGeometry
namespace SchemeOverField
namespace RationalTail
namespace ContractionChain

end ContractionChain
end RationalTail
end SchemeOverField
end AlgebraicGeometry
