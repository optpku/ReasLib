/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.FppfRestriction.Adequate
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u

/- Lemma 46.5.8 (restriction constructions): an adequate module sheaf has a canonical
fppf realization and small-site restrictions. -/

/- Lemma 46.5.8 (1): the small Zariski restriction of an adequate module sheaf is
quasi-coherent. -/

/- Lemma 46.5.8 (2): the small etale restriction of an adequate module sheaf is
quasi-coherent. -/

/- Lemma 46.5.8 (3): the small etale restriction is the module associated to the
small Zariski restriction. -/

/- Lemma 46.5.8 (4): an adequate module sheaf has zero positive-degree cohomology
over every affine scheme over the base. -/

/- Lemma 46.5.8 (5): the cohomology of the small Zariski restriction is canonically
isomorphic to the cohomology of the adequate module sheaf on the big site. -/

