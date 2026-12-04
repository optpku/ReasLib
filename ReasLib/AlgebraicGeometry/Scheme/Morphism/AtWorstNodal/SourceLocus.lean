/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus

/-!
# At-worst-nodal morphisms and source loci

This module re-exports the at-worst-nodal condition and the construction
of source loci for scheme morphism properties. The nodal condition requires
a syntomic morphism of relative dimension one whose singular subscheme,
cut out by the first Fitting ideal of the relative differentials, is
unramified over the base. A source locus is the union of the opens on which
the restricted morphism has the given property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry
namespace AtWorstNodal

end AtWorstNodal
end AlgebraicGeometry
