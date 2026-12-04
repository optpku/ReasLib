/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small.RingedTopos

/-!
# Ringed-site imports for the small étale topos

This module re-exports the small étale ringed-topos import bundle. It makes
available the scheme-site structure sheaves and their lifts, together with
constructions of morphisms and 2-morphisms of ringed topoi.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

end Hom
end Scheme
end AlgebraicGeometry
