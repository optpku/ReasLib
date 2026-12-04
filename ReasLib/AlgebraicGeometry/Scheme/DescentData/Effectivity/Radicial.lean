/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Radicial

/-!
# Radicial morphisms and effective descent

This module re-exports the effectivity setting for finite locally free
descent together with the theory of radicial morphisms. A radicial morphism
is injective on points and induces purely inseparable extensions of
residue fields.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DescentData
namespace IsEffective

end IsEffective
end DescentData
end Scheme
end AlgebraicGeometry
