/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Scheme-theoretic closure of an open subscheme

The scheme-theoretic closure of an open subscheme `U` of `X` is cut out by the
kernel ideal sheaf of the open immersion `U ⟶ X`. For another open subscheme
`V`, the same construction applied to `U ∩ V ⟶ V` gives the closure inside `V`.

The predicate `schemeTheoreticallyDense U` requires that the defining ideal
of this relative closure vanish for every open `V`.
-/

@[expose] public section

namespace AlgebraicGeometry

noncomputable section

open CategoryTheory Scheme

universe u

variable {X : Scheme.{u}}

/-- The ideal sheaf defining the scheme-theoretic closure of an open subscheme
`U ⊆ X`. -/
def schemeTheoreticClosureIdeal (U : X.Opens) : X.IdealSheafData :=
  U.ι.ker

/-- The scheme associated to the ideal sheaf defining the scheme-theoretic
closure of an open subscheme `U ⊆ X`. -/
def schemeTheoreticClosure (U : X.Opens) : Scheme :=
  (schemeTheoreticClosureIdeal U).subscheme

/-- The canonical closed immersion of the scheme-theoretic closure into `X`. -/
def schemeTheoreticClosureι (U : X.Opens) : schemeTheoreticClosure U ⟶ X :=
  (schemeTheoreticClosureIdeal U).subschemeι

/-- The ideal sheaf defining the scheme-theoretic closure of `U ∩ V` inside
an open subscheme `V ⊆ X`. -/
def schemeTheoreticClosureInIdeal (U V : X.Opens) : V.toScheme.IdealSheafData :=
  (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).ker

/-- The scheme associated to the ideal sheaf defining the scheme-theoretic
closure of `U ∩ V` inside an open subscheme `V ⊆ X`. -/
def schemeTheoreticClosureIn (U V : X.Opens) : Scheme :=
  (schemeTheoreticClosureInIdeal U V).subscheme

/-- The canonical closed immersion of the relative scheme-theoretic closure
into `V`. -/
def schemeTheoreticClosureInι (U V : X.Opens) : schemeTheoreticClosureIn U V ⟶ V :=
  (schemeTheoreticClosureInIdeal U V).subschemeι

/-- An open subscheme is scheme-theoretically dense when every relative
scheme-theoretic closure has bottom defining ideal. -/
def schemeTheoreticallyDense (U : X.Opens) : Prop :=
  ∀ V : X.Opens, schemeTheoreticClosureInIdeal U V = ⊥

end

end AlgebraicGeometry
