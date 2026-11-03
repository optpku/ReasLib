/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Basic

/-!
# Pointwise maps between constant pseudofunctors

Strong transformations and modifications induced pointwise by morphisms and
`2`-morphisms in the target bicategory, together with their hom functor.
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

section ConstantStrongTransImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: unfold `const`; naturality of the left and right unitors rewrites both
sides to the same composite. -/

/- Proof strategy: unfold `const`; expand the identity comparisons and apply the standard
left-right unitor compatibility for `h`. -/

/- Proof strategy: unfold `const`; all diagram arrows become identities, and the pentagon
and triangle coherence equations identify the two composites. -/

end Implementation

namespace Implementation

/- Proof strategy: unfold `constMap` and `const`; use naturality of `η` with both unitors,
then normalize whiskering by bicategory coherence. -/

end Implementation

/- Proof strategy: apply modification extensionality; each component is the identity
`2`-morphism by definition. -/

/- Proof strategy: apply modification extensionality; componentwise both sides are `η ≫ θ`. -/

end ConstantStrongTransImplementation

end Pseudofunctor

end CategoryTheory
