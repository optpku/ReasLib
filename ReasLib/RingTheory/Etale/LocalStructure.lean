/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Unramified.LocalStructure
public import ReasLib.RingTheory.Etale.Essential

/-!
# Local structure of étale algebras

This module re-exports standard étale presentations, local ring homomorphisms,
and the local structure theory of unramified algebras. It also exposes the
essentially étale predicates for algebras and ring homomorphisms, which combine
formal étaleness with essential finite presentation.
-/

@[expose] public section

universe u v

namespace RingHom.EssEtale

end RingHom.EssEtale

namespace Algebra

end Algebra
