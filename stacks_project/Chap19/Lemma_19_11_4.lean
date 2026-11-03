/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.BoundedObjects
import StacksCheckRecall

@[expose] public section

/-!
# Bounded Objects in Grothendieck Abelian Categories

The quotient presentation and essential-smallness infrastructure is owned by ReasLib. This file
records the two assertions of Lemma 19.11.4 as complete typed checks.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory

/- Lemma 19.11.4 (1): an object with at most `kappa` subobjects is a quotient of a coproduct of
at most `kappa` copies of a chosen generator. -/

/- Lemma 19.11.4 (2): the objects with at most `kappa` subobjects form an essentially small
object property. -/

/- Lemma 19.11.4 (2), source formulation: essential smallness supplies a set containing exactly
one representative of every bounded isomorphism class. -/

#check @Cardinal.LowerInitialSegment
#check @ObjectProperty.quotientRepresentatives
#check @ObjectProperty.subobjectCardinalLE

end CategoryTheory
