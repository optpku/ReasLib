/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.TerminalComparison
import StacksCheckRecall

/-!
# Site cohomology from hypercovering Cech representatives

The reusable owner models the statement by the filtered colimit over the homotopy refinement
category and exposes the comparison map together with its stagewise compatibility.
-/

open CategoryTheory

/- Proposition 25.10.2 (09VZ): there is a refinement-natural comparison from the filtered
colimit of Cech cohomology over terminal-presheaf hypercoverings to site cohomology whose map
at every coefficient sheaf is an isomorphism. -/

/- Proposition 25.10.2 (1): relative to one fixed comparison with the filtered-colimit model,
every site-cohomology class has a representative on one hypercovering. -/

/- Proposition 25.10.2 (2): two stage representatives determine the same site-cohomology class
exactly when they agree after pullback to a common hypercovering refinement. -/

-- Generic forms for arbitrary presheaf targets and any filtered refinement category.

