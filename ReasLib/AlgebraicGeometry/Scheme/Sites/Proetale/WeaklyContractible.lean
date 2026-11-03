/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Proetale.WContractible
public import ReasLib.CategoryTheory.Sites.WeaklyContractible

/-!
# Weak contractibility in pro-étale sites

For affine schemes, w-contractibility of global sections is equivalent to
weak contractibility and to the finite coproduct Zariski refinement property.
These characterizations hold both in the ambient pro-étale topology and in
bounded big pro-étale sites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace IsWContractibleRing

end IsWContractibleRing

namespace AlgebraicGeometry.Scheme.Proetale

end AlgebraicGeometry.Scheme.Proetale

namespace AlgebraicGeometry.BigProetaleSite

end AlgebraicGeometry.BigProetaleSite
