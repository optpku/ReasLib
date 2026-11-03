/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Predeformation
import StacksCheckRecall

/-!
# Infinitesimal automorphisms of a predeformation category

If `p` is a predeformation category, residue-fibre automorphism groups are trivial,
so `Inf_x0(F)` is the full dual-number automorphism group and is independent of the
chosen residue-fibre object. The resulting group `Inf(F)` identifies with
`Inf_x0(F)` after slicing, analogously to `T F_x0 = T_x0 F` in Remark 90.12.5.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor
open Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

/- Remark 90.19.4 (1): for x0 in Ob(F(k)) the automorphism group Aut_k(x0) is trivial
and hence Inf_x0(F) = Aut_{k[ε]}(x'_0). -/

/- Remark 90.19.4 (2): for x0, y0 in Ob(F(k)) there is a unique isomorphism x0 ⟶ y0
and hence a canonical identification Inf_x0(F) = Inf_y0(F). -/

/- Remark 90.19.4 (3): since F(k) is nonempty, choosing x0 in Ob(F(k)) and setting
Inf(F) = Inf_x0(F) yields a well-defined group of infinitesimal automorphisms of F. -/

/- Remark 90.19.4 (4): with this notation Inf(F_x0) = Inf_x0(F). Compare with the
equality T F_x0 = T_x0 F in Remark 90.12.5. -/

