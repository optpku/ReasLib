/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.StrongTrans

/-!
# The varying constant-diagram pseudofunctor

The pseudofunctor from a bicategory into its bicategory of constant diagrams,
together with its object, morphism, cell, and comparison computations.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

universe wJ vJ uJ

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

section ConstantDiagramImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: unfold `constMap` and normalize the identity transformation unitors by
bicategory coherence. -/

/- Proof strategy: unfold strong-transformation composition and `constMap`; componentwise
both sides are `f ≫ g`, and the rest is bicategory coherence. -/

/- Proof strategy: evaluate modifications componentwise, unfold `constMap₂`, and use the
ambient left-whiskering law. -/

/- Proof strategy: evaluate modifications componentwise, unfold `constMap₂`, and use the
ambient right-whiskering law. -/

/- Proof strategy: evaluate modifications at each object of `J`; comparison components are
identities, leaving ambient associator coherence. -/

/- Proof strategy: evaluate componentwise and reduce to the ambient triangle coherence for the
identity comparison and left unitor. -/

/- Proof strategy: evaluate componentwise and reduce to the ambient triangle coherence for the
identity comparison and right unitor. -/

end Implementation

end ConstantDiagramImplementation

end Pseudofunctor

end CategoryTheory
