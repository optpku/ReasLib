/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.PullbackSections

/-!
# Pullback of modules along restriction morphisms of scheme sites

The restriction morphisms from standard big and small étale sites to the small Zariski
site form commutative squares with the corresponding morphisms induced by a scheme map.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big

namespace AlgebraicGeometry.Scheme.SiteRestriction

end AlgebraicGeometry.Scheme.SiteRestriction
