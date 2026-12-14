/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact
public import ReasLib.CategoryTheory.Filtration.Derived.Injective
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor.RightDerived

/-!
# Short names for finite filtered derived comparisons

The source-faithful owners in `DecreasingFilteredObject.FiniteDerived.Plus` predate the neutral
`FilteredComplex.RightDerived.Finite` vocabulary and have long namespaces.  This file is an
export-only compatibility layer: it introduces no second construction and preserves every
assumption and comparison theorem of the original owners.
-/

@[expose] public section

namespace CategoryTheory.FilteredComplex.RightDerived.Finite

namespace LeftExact

end LeftExact

namespace Injective

namespace RightDerived

namespace isoOfEnoughInjectives

end isoOfEnoughInjectives

end RightDerived
end Injective

namespace Graded

namespace canonicalIso

end canonicalIso

end Graded

namespace Forget

namespace canonicalIso

end canonicalIso

end Forget

end CategoryTheory.FilteredComplex.RightDerived.Finite
