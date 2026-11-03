/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Cohomology.Resolution
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedBimodule
open DifferentialGradedBimodule.InternalHom.Derived.Cohomology

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

variable  (n : ℤ)

/- Lemma 22.31.4 (0CS5): a property-I resolution computes internal-Hom cohomology as shifted
morphisms in the derived category of right DG `B`-modules. -/

/- The source-independent bifunctorial formulation is a companion library interface. -/

/- A property-I resolution is the reusable computational specialization of the natural
bifunctorial statement. -/

/- The reusable model layer identifies the chosen property-I resolution with the abstract
derived internal-Hom object before taking cohomology. -/

/- Compatible strict maps of property-I resolutions compose, and both the model and cohomology
comparisons are natural in such maps. -/

/- Canonical comparisons through the abstract derived value make the result independent of the
chosen property-I resolution, without choosing a strict comparison map. -/

/- The model-based equivalence agrees with the direct K-injective construction. -/

/- The reusable formulation removes the chosen resolution from the public surface and is natural
in the derived target. -/

/- The functorial formulation uses the canonical universe lift required by derived morphisms. -/

/- The strongest library-facing form is defined on the opposite derived bimodule category and
is covariantly natural in the derived target. -/

/- On strict representatives, both sides expose canonical objectwise comparisons with the
fixed-source formulation. -/

/- Pullback along the strict-bimodule localization recovers the strict-source comparison. -/

