/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Neighborhood
public import ReasLib.AlgebraicGeometry.Noetherian.Topology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.FinitePresentation.Neighborhood

/-!
# Neighborhood properties of coherent module sheaves

On a locally Noetherian scheme, stalkwise vanishing of a coherent module sheaf and stalkwise
injectivity, surjectivity, or bijectivity of a morphism of coherent module sheaves persist on an
open neighborhood.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsCoherent

end AlgebraicGeometry.Scheme.Modules.IsCoherent
