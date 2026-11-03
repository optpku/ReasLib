/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Bifunctor
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedBimodule

universe u v w x y

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

/-!
# Lemma 22.33.3 (09S3)

The reusable owner constructs the tensor map in the bimodule variable before passing through
the intrinsic homotopy and derived categories.
-/

/- Lemma 22.33.3 (09S3): a bimodule morphism induces the canonical transformation between
total left-derived tensor functors. -/

/- A bimodule quasi-isomorphism induces an isomorphism of derived tensor functors. -/

/- The construction is owned by explicit maps on tensor quotients and their homotopy-category
natural transformations. -/

/- A strict bimodule isomorphism and both of its maps are carried through the source and total
derived comparison layers. -/

/- The enrichment laws are owned once by total left derivation; the tensor statements below
are its covariant parameter specialization. -/

/- The full family of derived tensor functors is additive and linear in the bimodule parameter. -/

/- The stable library owner is covariant on the full derived category of bimodules and records
its comparison with strict representatives. -/

/- Property-P representatives expose the quasi-isomorphism-to-`IsIso` bridge used in the
derived argument. -/

