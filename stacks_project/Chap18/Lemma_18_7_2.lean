/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Reduction.Equivalence
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 18.7.2

Source-facing checks for reduction of arbitrary morphisms of ringed topoi to morphisms presented
by finite-limit functors of sites.
-/

open CategoryTheory Limits

universe u v w uI uG

namespace RingedSite.ToposHom

variable [UnivLE.{max u v, w}]

/- Lemma 18.7.2 (03CR), clauses (1)--(6): an arbitrary morphism of ringed topoi admits a bundled
site reduction with canonical transported structure sheaves. -/

/- Lemma 18.7.2 (03CR) (1): the source comparison is induced by a special cocontinuous functor
and is a ringed equivalence. -/

/- Lemma 18.7.2 (03CR) (2): the target comparison is induced by a special cocontinuous functor
and is a ringed equivalence. -/

/- Lemma 18.7.2 (03CR) (3): the replacement source structure sheaf is the canonical direct-image
transport, with its canonical comparison to the original structure sheaf. -/

/- Lemma 18.7.2 (03CR) (4): the replacement target structure sheaf is the canonical direct-image
transport, with its canonical comparison to the original structure sheaf. -/

/- Lemma 18.7.2 (03CR) (5): both replacement sites are subcanonical and have all finite limits. -/

/- Lemma 18.7.2 (03CR) (6): the middle morphism is induced by a continuous finite-limit functor,
and the bundled squares record compatibility with the original ringed-topos morphism. -/

variable {I : Type uI} {G : Type uG}

/- Lemma 18.7.2 (03CR) (7): prescribed source and target families can simultaneously become
representable on the replacement sites. -/

section Equivalence

/- Lemma 18.7.2 (03CR), moreover: a ringed equivalence admits one common replacement site and
structure sheaf, with identity middle morphism. -/

/- The common-site specialization can retain the prescribed representable families. -/

end Equivalence

end RingedSite.ToposHom
