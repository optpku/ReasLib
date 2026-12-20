/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangles of relatively pseudo-coherent derived objects

The presentationwise relative predicates inherit the shifted two-out-of-three behavior of
absolute pseudo-coherence after restriction to each polynomial presentation.

@stack 0674
-/

@[expose] public section

noncomputable section

open CategoryTheory ObjectProperty Pretriangulated
open scoped ZeroObject

universe u v

namespace CategoryTheory.DerivedCategory

variable {R : Type u} {A : Type v}
variable [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]

local notation "DModA" => DerivedCategory (ModuleCat A)

namespace IsMPseudoCoherentRelativeTo

private theorem isMPseudoCoherent_of_iso {S : Type*} [Ring S]
    {K L : DerivedCategory (ModuleCat S)} (e : K ≅ L) {m : ℤ}
    (hK : K.IsMPseudoCoherent m) : L.IsMPseudoCoherent m := by
  obtain ⟨E, hb, hE, f, hf, hm⟩ := hK
  refine ⟨E, hb, hE, f ≫ e.hom, ?_, ?_⟩
  · intro i hi
    haveI := hf i hi
    rw [Functor.map_comp]
    infer_instance
  · haveI := hm
    rw [Functor.map_comp]
    infer_instance

/-- Relative `m`-pseudo-coherence is invariant under isomorphism. -/
@[stacks 0674 "relative m-pseudo-coherence isomorphism invariance"]
instance isClosedUnderIsomorphisms (m : ℤ) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun K : DModA ↦ K.IsMPseudoCoherentRelativeTo R m) where
  of_iso e hK n α hα :=
    isMPseudoCoherent_of_iso
      ((ModuleCat.restrictScalarsMapDerivedCategory α.toRingHom).mapIso e) (hK n α hα)

end IsMPseudoCoherentRelativeTo

namespace IsPseudoCoherentRelativeTo

/-- Relative pseudo-coherence is invariant under isomorphism. -/
@[stacks 0674 "relative pseudo-coherence isomorphism invariance"]
instance isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun K : DModA ↦ K.IsPseudoCoherentRelativeTo R) where
  of_iso e hK m :=
    ObjectProperty.prop_of_iso
      (fun K : DModA ↦ K.IsMPseudoCoherentRelativeTo R m) e (hK m)

end IsPseudoCoherentRelativeTo

end CategoryTheory.DerivedCategory
