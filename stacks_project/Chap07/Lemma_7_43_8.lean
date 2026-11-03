/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import ReasLib.CategoryTheory.Sites.Topos.ClosedImmersion.Exactness
public import StacksCheckRecall.CommandCrossRef

/-!
# Lemma 7.43.8

The generic fully-faithful and reflection consequences belong to the
left-exact-adjunction API.  ReasLib's closed-immersion leaf adds only the
three preservation instances not implied by an embedding alone.
-/

@[expose] public section

/- Lemma 7.43.8 (08M1) (1): direct image of a closed immersion is fully
faithful. -/
@[stacks 08M1 "(1)"] #check @CategoryTheory.LeftExactAdjunction.IsEmbedding.pushforwardFullyFaithful

/- Lemma 7.43.8 (08M1) (2): direct image preserves epimorphisms. -/

/- Lemma 7.43.8 (08M1) (3): direct image preserves coequalizers. -/

/- Lemma 7.43.8 (08M1) (4): direct image preserves pushouts. -/

/- Lemma 7.43.8 (08M1) (5): direct image reflects monomorphisms. -/

/- Lemma 7.43.8 (08M1) (6): direct image reflects epimorphisms. -/

/- Lemma 7.43.8 (08M1) (7): direct image reflects isomorphisms. -/

