/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Picard groups of schemes

This file is the scheme-level specialization of the Picard group of a commutative ringed site.
It keeps the generic construction as the unique data owner while exposing signatures in terms
of `X.Modules`, without leaking the opens-site presentation to scheme-level clients.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace Modules

end Modules

namespace PicardGroup

end PicardGroup

end AlgebraicGeometry.Scheme
