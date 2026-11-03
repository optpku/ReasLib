/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Pseudofunctor.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Diagram
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Map

/-!
# Constant diagrams and postcomposition

The canonical strong transformation comparing constant diagrams before and after
postcomposition by a pseudofunctor.
-/

@[expose] public section

universe wB vB uB wD vD uD wJ vJ uJ

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {D : Type uD} [Bicategory.{wD, vD} D]

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

section MapConstTransformation

variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

namespace Implementation

/- Proof strategy: expand `mapConst`, `constMap`, and postcomposition. The two pastings reduce to
naturality of the left and right unitors around `K.map f`, together with the identity and
composition coherence of `K`. -/

end Implementation

/- Proof strategy: unfold `mapConst.transformation.naturalityIso` and `StrongTrans.isoMk`; read the
forward component of the explicitly supplied pointwise isomorphism. -/

/- Proof strategy: unfold `mapConst.transformation.naturalityIso` and `StrongTrans.isoMk`; read the
inverse component of the explicitly supplied pointwise isomorphism. -/

namespace Implementation

/- Proof strategy: apply modification extensionality and evaluate at each `j : J`; the equation
is naturality of the unitors with respect to `K.map₂ η`. -/

/- Proof strategy: evaluate the modification equation at every `j : J`; expand the unit
comparisons of composition, `constDiagram`, and `postcomp`, then apply the identity coherence of
`K`. -/

/- Proof strategy: apply modification extensionality and evaluate pointwise. The resulting
pasting is the composition coherence of `K` together with associator and unitor coherence. -/

end Implementation

/- Proof strategy: unfold `mapConst.transformation` and read its component field. -/

/- Proof strategy: rewrite with `mapConst.transformation.app` and `mapConst.app`. -/

/- Proof strategy: rewrite with `mapConst.transformation.app` and `mapConst.naturality`. -/

/- Proof strategy: unfold `mapConst.transformation` and read its naturality field. -/

/- Proof strategy: rewrite with `mapConst.transformation.naturality` and
`mapConst.transformation.naturalityIso.hom_app`. -/

/- Proof strategy: rewrite with `mapConst.transformation.naturality` and
`mapConst.transformation.naturalityIso.inv_app`. -/

/- Data audit (mathlib 4.32): `mapConst.transformation` stores every strong-transformation
component and every naturality isomorphism explicitly. The forward and inverse modification
components of its naturality isomorphisms are unitors; any `sorryAx` is confined to
modification naturality and strong-transformation coherence equations. -/

end MapConstTransformation

end Pseudofunctor

end CategoryTheory
