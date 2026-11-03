/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Isomorphism
public import ReasLib.RingTheory.Extension.Generators.Reindex

/-!
# Reindexing naive cotangent complexes

This file packages the invariance of a presentationwise naive cotangent complex under an
equivalence of its generator type.  Both directions are induced by polynomial-variable
renaming; no isomorphism is selected from a Prop-valued existence statement.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace Algebra.Extension.NaiveCotangent

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {ι ι' : Type w}

end Algebra.Extension.NaiveCotangent
