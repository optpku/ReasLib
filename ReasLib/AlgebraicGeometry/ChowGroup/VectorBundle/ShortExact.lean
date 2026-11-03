/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.VectorBundle.Map
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Canonical
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.TopChern

/-!
# Chow classes of subbundles in short exact sequences
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.AssociatedVectorBundle

open Scheme.AssociatedVectorBundle

end AlgebraicGeometry.ChowGroup.AssociatedVectorBundle

namespace AlgebraicGeometry.ChowGroup.AssociatedVectorBundle.ShortExact

open Scheme.AssociatedVectorBundle

end AlgebraicGeometry.ChowGroup.AssociatedVectorBundle.ShortExact

namespace AlgebraicGeometry
namespace ChowGroup
namespace AssociatedVectorBundle
namespace ShortExact

open Scheme.AssociatedVectorBundle

end ShortExact
end AssociatedVectorBundle
end ChowGroup
end AlgebraicGeometry
