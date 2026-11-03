/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Milnor
import StacksCheckRecall

/-!
# Milnor sequences for derived completion

@stack 0EET
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

-- Local instance justification (search instability): expose the standard
-- derived localization only while spelling the source Milnor sequences.
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

local notation "H" => DerivedCategory.homologyFunctor (ModuleCat A)

/- Lemma 15.95.3 (1): the cohomology of the derived completion of a module sits between
`R¹ lim Tor_{i+1}` and `lim Tor_i` in a short exact sequence. -/

/- Lemma 15.95.3 (2): the analogous Milnor short exact sequence holds for a bounded-above
derived object. -/

#check fun (I : Ideal A) (M : ModuleCat A) (p : ℕ) ↦
  (CategoryTheory.DerivedCategory.IdealPower.torSystem I M p :
    SequentialInverseSystem (ModuleCat A))

