/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/SerreClass/Localization.lean
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Algebra.Homology.ShortComplex.ShortExact

/-! # Serre quotients, faithful descent and lifting short exact sequences -/

@[expose] public section

section

open CategoryTheory Limits

universe uA vA

namespace CategoryTheory.ObjectProperty.SerreClassLocalization

variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

/-- The canonical Serre localization carries its coherent abelian-category structure. -/
@[stacks 02MS]
noncomputable instance instAbelianLocalization :
    Abelian P.isoModSerre.Localization :=
  abelian P.isoModSerre.Q P

/-- The canonical Serre quotient preserves finite limits.  This is a global owner instance so
downstream derived-category constructions do not need to rebuild the exactness data locally. -/
@[stacks 02MS]
noncomputable instance quotient_preservesFiniteLimits :
    PreservesFiniteLimits P.isoModSerre.Q :=
  preservesFiniteLimits P.isoModSerre.Q P

/-- The canonical Serre quotient preserves finite colimits.  Together with
`quotient_preservesFiniteLimits`, this is the canonical exactness interface for the quotient. -/
@[stacks 02MS]
noncomputable instance quotient_preservesFiniteColimits :
    PreservesFiniteColimits P.isoModSerre.Q :=
  preservesFiniteColimits P.isoModSerre.Q P

/-- The canonical Serre quotient functor is essentially surjective. -/
@[stacks 02MS]
noncomputable instance instEssSurjQuotientFunctor : P.isoModSerre.Q.EssSurj :=
  Localization.essSurj P.isoModSerre.Q P.isoModSerre

end CategoryTheory.ObjectProperty.SerreClassLocalization

end

namespace CategoryTheory.ObjectProperty.SerreClassLocalization

open Limits

section Faithful

variable {C D B : Type*} [Category* C] [Category* D] [Category* B] [Abelian C] [Abelian B]
  (L : C ⥤ D) (P : ObjectProperty C) [P.IsSerreClass] [L.IsLocalization P.isoModSerre]
  [Preadditive D] [L.Additive] {F : C ⥤ B}
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] (G : D ⥤ B) (e : L ⋙ G ≅ F)

/-- An exact functor killing `f` kills the image of `f`: the image injects into the target after
applying `F`, and that mono is zero because it is preceded by the epi `F.map (factorThruImage f)`
onto it. -/
lemma isZero_obj_image_of_map_eq_zero {X Y : C} (f : X ⟶ Y) (hf : F.map f = 0) :
    IsZero (F.obj (Abelian.image f)) := by
  have : Mono (F.map (Abelian.image.ι f)) := F.map_mono _
  refine IsZero.of_mono_eq_zero (F.map (Abelian.image.ι f)) ?_
  rw [← cancel_epi (F.map (Abelian.factorThruImage f)), comp_zero, ← F.map_comp,
    Abelian.image.fac, hf]

omit [PreservesFiniteColimits F] in
include L P e in
/-- A lift of an exact functor through the localization is additive. -/
lemma additive_of_iso : G.Additive := by
  have : F.Additive := F.additive_of_preserves_binary_products
  have : (L ⋙ G).Additive := Functor.additive_of_iso e.symm
  exact (Localization.functor_additive_iff L P.isoModSerre G).2 inferInstance

include L P e in
/-- **Stacks 06XK**, for an arbitrary lift `G` of `F` through `L`.

Left to right: if `F X = 0` then `G` kills the identity of `L.obj X`, so faithfulness forces
`𝟙 (L.obj X) = 0`, i.e. `L.obj X` is a zero object, i.e. `X` lies in `P` by `isZero_obj_iff`.

Right to left: `P.isoModSerre` has a calculus of left fractions, so by
`Functor.faithful_of_comp_cancel_zero_of_hasLeftCalculusOfFractions` it suffices to see that `G`
kills no nonzero morphism in the image of `L`. If `G (L f) = 0` then `F f = 0`, so the image of `f`
lies in `Ker F = P`, and `map_eq_zero_iff` gives `L f = 0`. -/
theorem faithful_iff : G.Faithful ↔ P = F.kernel := by
  have hG : G.Additive := additive_of_iso L P G e
  have hinv : P.isoModSerre.IsInvertedBy F := by
    rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ e]
    exact MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts L _) _
  have hle : P ≤ F.kernel := P.le_kernel_of_isoModSerre_isInvertedBy F hinv
  constructor
  · intro _
    refine le_antisymm hle (fun X hX ↦ ?_)
    rw [← isZero_obj_iff L P, IsZero.iff_id_eq_zero]
    refine (G.map_injective_iff _ _).1 ?_
    rw [G.map_id, G.map_zero]
    exact ((e.app X).isZero_iff.2 ((prop_inverseImage_iff _ _ _).1 hX)).eq_of_src _ _
  · intro hP
    refine Functor.faithful_of_comp_cancel_zero_of_hasLeftCalculusOfFractions L P.isoModSerre G
      (fun X Y f hf ↦ ?_)
    have hFf : F.map f = 0 := by
      have h := e.inv.naturality f
      rw [Functor.comp_map, hf, comp_zero] at h
      rw [← cancel_mono (e.inv.app Y), h, zero_comp]
    rw [map_eq_zero_iff L P]
    exact hP.ge _ ((prop_inverseImage_iff _ _ _).2 (isZero_obj_image_of_map_eq_zero f hFf))

section CanonicalLift

variable (F)

/-- The functor `F̄ : A/C ⥤ B` induced by an exact `F` whose kernel contains `C`. Exactness of `F`
turns `P ≤ F.kernel` into `P.isoModSerre.IsInvertedBy F`, which is what `Localization.lift`
wants. -/
@[stacks 06XK]
noncomputable def liftOfLeKernel (hP : P ≤ F.kernel) : D ⥤ B :=
  Localization.lift F ((P.isoModSerre_isInvertedBy_iff F).2 hP) L

/-- The induced functor does lift `F`, that is `L ⋙ F̄ ≅ F`. -/
noncomputable def liftOfLeKernelFac (hP : P ≤ F.kernel) : L ⋙ liftOfLeKernel L P F hP ≅ F :=
  Localization.fac F _ L

/-- **Stacks 06XK.** For an exact `F : A ⥤ B` and a Serre subcategory `C ⊂ A` contained in `Ker F`,
the induced functor `F̄ : A/C ⥤ B` is faithful exactly when `C` is all of `Ker F`. -/
@[stacks 06XK]
theorem faithful_liftOfLeKernel_iff (hP : P ≤ F.kernel) :
    (liftOfLeKernel L P F hP).Faithful ↔ P = F.kernel :=
  faithful_iff L P _ (liftOfLeKernelFac L P F hP)

/-- An exact functor killing the Serre class descends to an exact functor. -/
theorem liftOfLeKernel_exact (hP : P ≤ F.kernel) :
    exactFunctor D B (liftOfLeKernel L P F hP) := by
  rw [← exactFunctor_comp_iff L P]
  exact ObjectProperty.prop_of_iso _ (liftOfLeKernelFac L P F hP).symm
    ((exactFunctor_iff F).2 ⟨inferInstance, inferInstance⟩)

instance (hP : P ≤ F.kernel) : PreservesFiniteLimits (liftOfLeKernel L P F hP) :=
  ((exactFunctor_iff _).1 (liftOfLeKernel_exact L P F hP)).1

instance (hP : P ≤ F.kernel) : PreservesFiniteColimits (liftOfLeKernel L P F hP) :=
  ((exactFunctor_iff _).1 (liftOfLeKernel_exact L P F hP)).2

/-- The bundled exact functor on a Serre quotient. -/
@[stacks 06XK]
noncomputable def inducedExactFunctor (G : C ⥤ₑ B) (hP : P ≤ G.obj.kernel) : D ⥤ₑ B :=
  ⟨liftOfLeKernel L P G.obj hP, liftOfLeKernel_exact L P G.obj hP⟩

end CanonicalLift

end Faithful

section ShortExact

variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  (L : C ⥤ D) (P : ObjectProperty C) [P.IsSerreClass] [L.IsLocalization P.isoModSerre]
  [Preadditive D] [L.Additive]

include P in
/-- The localization functor `L` sends short exact sequences to short exact sequences, since it
is exact (`preservesFiniteLimits` and `preservesFiniteColimits`, part of Stacks 02MS). The short
complex `S` is strict-implicit, so that `shortExact_map L P` is itself a proof of
`∀ ⦃S⦄, S.ShortExact → (S.map L).ShortExact`. -/
lemma shortExact_map ⦃S : ShortComplex C⦄ (hS : S.ShortExact) : (S.map L).ShortExact := by
  have := preservesFiniteLimits L P
  have := preservesFiniteColimits L P
  exact hS.map_of_exact L

include P in
/-- Every short exact sequence `S` of `D` is isomorphic to `T.map L` for some short exact
sequence `T` of `C`: the lifting of short exact sequences in the proof of Stacks 02MX (1), which
Stacks takes from the proofs of 02MS and 05QG.

By `epi_iff`, the arrow `S.g` is isomorphic to `L.map g` for an epimorphism `g` of `C`. The
kernel of `g` followed by `g` is short exact, and so is its image under `L`, which is then
isomorphic to `S` because a short exact sequence is determined up to isomorphism by its second
arrow (`ShortComplex.ShortExact.isoMk`). -/
lemma exists_shortExact_map_iso (S : ShortComplex D) (hS : S.ShortExact) :
    ∃ T : ShortComplex C, T.ShortExact ∧ Nonempty (T.map L ≅ S) := by
  let := abelian L P
  obtain ⟨X, Y, g, _, ⟨e⟩⟩ := (epi_iff L P S.g).1 hS.epi_g
  have hT := ShortComplex.shortExact_mk_kernel_ι g
  exact ⟨_, hT, ⟨(shortExact_map L P hT).isoMk hS ⟨e.hom.left, e.inv.left, by simp, by simp⟩
    ⟨e.hom.right, e.inv.right, by simp, by simp⟩ (Arrow.w_mk e.hom)⟩⟩

/-- **Stacks 02MX (2)**, exactness in the quotient: a short complex `T` becomes exact after
applying `L` if and only if its homology satisfies `P`.

For a 2-periodic complex `(M, φ, ψ)` (Stacks 02MW), that is `φ ψ : M ⟶ M` with `φ ≫ ψ = 0` and
`ψ ≫ φ = 0`, the homology objects of `ShortComplex.mk φ ψ _` and `ShortComplex.mk ψ φ _` are
`H⁰(M, φ, ψ) = Ker ψ / Im φ` and `H¹(M, φ, ψ) = Ker φ / Im ψ`. Applied to these two short
complexes, this lemma is the "in other words" of 02MX (2): `(M, φ, ψ)` becomes exact in the
quotient if and only if `H⁰(M, φ, ψ)` and `H¹(M, φ, ψ)` satisfy `P`. -/
@[stacks 02MX "(2): `(M, φ, ψ)` becomes exact in `D` iff its homology satisfies `P`"]
lemma exact_map_iff (T : ShortComplex C) : (T.map L).Exact ↔ P T.homology := by
  have := preservesFiniteLimits L P
  have := preservesFiniteColimits L P
  rw [ShortComplex.exact_iff_isZero_homology, (T.mapHomologyIso L).isZero_iff,
    isZero_obj_iff L P]

end ShortExact

end SerreClassLocalization

end CategoryTheory.ObjectProperty
