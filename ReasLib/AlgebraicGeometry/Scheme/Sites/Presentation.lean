/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation

/-!
# Containment of chosen big-site presentations

Selected schemes and covering families in a chosen presentation have images in
the ambient category of schemes. These images give the natural containment
relation between presentations and have common extensions for small indexed
families.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace AlgebraicGeometry.ChosenBigSite

variable {P : Precoverage Scheme.{u}}

end AlgebraicGeometry.ChosenBigSite
