/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed

/-!
# The small étale ringed topos

This module reexports the ringed-site constructions for the small étale
site, including the universe-lifted structure sheaf and the structure
sheaf maps for standard scheme sites. It also exposes the passage from
ringed-site morphisms to ringed-topos morphisms and the theory of
2-morphisms between ringed-topos morphisms.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Etale
namespace Small

end Small
end Etale
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Etale

end Etale
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

end Hom
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

end Hom
end Scheme
end AlgebraicGeometry
