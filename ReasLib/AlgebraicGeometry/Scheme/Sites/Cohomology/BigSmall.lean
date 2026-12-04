/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# Site constructions for big and small sheaf cohomology

This module brings together constructions for the small Zariski and étale sites and the
general theory of sheaf cohomology. Its étale imports include the relocalization functor
that sends an étale scheme over a base to the same scheme over another base by composition.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
