/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.NumberField.Ramification.EtaleCover
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped NumberField

noncomputable section

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/- Example 41.8.3 (1): the inclusion of rings of integers induces a morphism on spectra. -/
@[stacks 024Z] #check
  (NumberField.Ramification.specMap K L : Spec (.of (𝓞 L)) ⟶ Spec (.of (𝓞 K)))

/- Example 41.8.3 (2): scheme-theoretic and conventional pointwise unramifiedness agree. -/

/- Example 41.8.3 (3): the different is the annihilator of the module of Kähler differentials. -/

/- Example 41.8.3 (4): the relative discriminant is an ideal in the base ring of integers. -/
@[stacks 024Z] #check
  (NumberField.Ramification.discriminantIdeal K L : Ideal (𝓞 K))

/- Example 41.8.3 (5): the relative discriminant is the relative norm of the different. -/

/- Example 41.8.3 (6): the discriminant zero locus is the locus of ramified base primes. -/

/- Example 41.8.3 (7): the complement of the different defines an open subscheme. -/
@[stacks 024Z] #check
  (NumberField.Ramification.differentOpen K L : (Spec (.of (𝓞 L))).Opens)

/- Example 41.8.3 (8): the conventional unramified locus is the different complement. -/

/- Example 41.8.3 (9): the morphism from the different complement is unramified. -/

/- Example 41.8.3 (10): the morphism from the different complement is flat. -/

/- Example 41.8.3 (11): the morphism from the different complement is étale. -/

/- Example 41.8.3 (12): the complement of the discriminant defines an open subscheme. -/
@[stacks 024Z] #check
  (NumberField.Ramification.discriminantOpen K L : (Spec (.of (𝓞 K))).Opens)

section

variable [IsGalois K L]

/- Example 41.8.3 (13): for a Galois extension, the discriminant complement pulls back to the
different complement. -/

/- Example 41.8.3 (14): restricting over the discriminant complement gives the Galois cover. -/
@[stacks 024Z] #check
  (NumberField.Ramification.cover K L :
    (NumberField.Ramification.specMap K L ⁻¹ᵁ
          NumberField.Ramification.discriminantOpen K L).toScheme ⟶
      NumberField.Ramification.discriminantOpen K L)

/- Example 41.8.3 (15): the Galois cover over the discriminant complement is finite. -/

/- Example 41.8.3 (16): the Galois cover over the discriminant complement is étale. -/

/- Example 41.8.3 (17): the Galois cover over the discriminant complement is surjective. -/

end
