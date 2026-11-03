/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.Category

/-!
# Isomorphism projections for bundled Cartan--Eilenberg maps

An isomorphism in the bundled resolution category has isomorphic source and double-complex
components.  These projection instances are the bridge used by the view and total support
leaves; they avoid asking downstream code to unpack the bundled category morphism manually.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CochainComplex.CartanEilenbergResolution.Bundled

variable {A : Type u} [Category.{v} A] [Abelian A]

section

variable {X Y : Bundled A}  

end

end CochainComplex.CartanEilenbergResolution.Bundled
