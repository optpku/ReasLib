/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Depth
import StacksCheckRecall

@[expose] public section

open scoped ENat

noncomputable section

universe u

/- Lemma 31.6.6 (1): a point outside the image of a quasi-compact and quasi-separated morphism
is not weakly associated to the pushforward of a quasicoherent module. -/

/- Lemma 31.6.6 (2): a point outside the image is not associated to the pushforward when its
target stalk is Noetherian. -/

/- Lemma 31.6.6 (3): outside the image, a finite pushforward stalk over a Noetherian target
stalk has depth at least two. -/

/- Lemma 31.6.6 (4): flatness over the base transfers a regular element in the target maximal
ideal to the corresponding pushforward stalk. -/

/- Lemma 31.6.6 (5), first conclusion: for a regular pair in the target maximal ideal and a
module flat over the base, the first element acts regularly on the pushforward stalk. -/

/- Lemma 31.6.6 (5), second conclusion: for a regular pair in the target maximal ideal and a
module flat over the base, the second element acts regularly after quotienting the pushforward
stalk by the first. -/

/- Lemma 31.6.6 (6): if a quasicoherent module is flat over the base and its pushforward stalk
is finite, that stalk has depth at least the minimum of two and the depth of the target ring. -/

