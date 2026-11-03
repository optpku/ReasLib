/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.IndEtaleEnvelope.Envelope
public import ReasLib.RingTheory.Etale.Retraction
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

/-!
# Sequential iteration of the ind-étale envelope

The iterates of the ind-étale envelope form a sequential diagram of commutative
rings. Its colimit is a faithfully flat ind-étale algebra over the initial ring
such that every faithfully flat étale algebra over it admits a retraction.
Stages are indexed from zero, with `iterate A 0 = IndEtaleEnvelope A`.
-/

@[expose] public section

universe u

open CategoryTheory Limits CommRingCat

namespace Algebra.IndEtaleEnvelope

end Algebra.IndEtaleEnvelope
