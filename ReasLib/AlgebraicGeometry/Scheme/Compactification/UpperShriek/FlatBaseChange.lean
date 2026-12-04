/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback.Flat

/-!
# Upper shriek and flat base change

This module brings together the compactification interfaces for separated finite-type
schemes over a Noetherian base and the flat pullback interfaces for derived categories
with quasicoherent cohomology. The exports include the inclusions from boundedness
subcategories into the corresponding unbounded derived category.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open DerivedQCoh.Flat

namespace Compactification.Of

end Compactification.Of
end AlgebraicGeometry.Scheme
