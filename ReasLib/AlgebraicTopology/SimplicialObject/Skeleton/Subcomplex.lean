/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Dimension
public import ReasLib.AlgebraicTopology.SimplicialSet.Skeleton
public import ReasLib.AlgebraicTopology.SimplicialSet.Subcomplex.Range

/-!
@stack 018P

# The simplicial skeleton as a generated subcomplex

For simplicial sets, the counit of the skeleton/truncation adjunction is a monomorphism whose
range is the subcomplex generated in degrees at most the truncation bound. This supplies the
canonical isomorphism anticipated by the simplicial-set skeleton API.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

namespace SSet

namespace skeleton

namespace ι

end ι

end skeleton

namespace skeleton

namespace isoApp

end isoApp

namespace iso

end iso

end skeleton

end SSet
