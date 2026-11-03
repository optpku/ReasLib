/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Basic

/-!
# Standard V coverings along directed affine limits

Singleton standard `V` coverings of a directed inverse limit of affine schemes
over an affine base are equivalent to standard `V` coverings at every stage.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
namespace AffineFamilyOver

namespace IsStandardVCover

end IsStandardVCover

end AffineFamilyOver
end AlgebraicGeometry
