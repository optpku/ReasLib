/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.V.Basic

/-!
# Refinements and coproducts of valuative covers

The concrete operations on finite affine families are topology-independent and
are reexported from `Scheme.Cover.AffineFamily.Refinement`. This leaf adds
their closure and characterization properties for standard `V` covers.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

noncomputable section

namespace AffineFamilyOver

variable {T : Scheme.{u}}

namespace IsStandardVCover

end IsStandardVCover

variable {T' : Scheme.{u}}

namespace IsStandardVCover

end IsStandardVCover

end AffineFamilyOver

end

end AlgebraicGeometry
