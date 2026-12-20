/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.Embedding.Restriction
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating
public import ReasLib.AlgebraicTopology.Cech.Conerve.Coprojection
public import ReasLib.RingTheory.Sequence.Koszul.Power
import Mathlib.Tactic.CrossRefAttribute

/-!
# The powered Koszul direct system for the extended Cech complex

This owner records the source-facing sequential system in Lemma 15.29.6.  The stages are
cohomologically reindexed over `ℕ`; in degree `p` the exterior degree is `r - p`, and the
transition is multiplication by the product of the complementary family members.  This is the
direct system used in the Stacks proof, rather than the inverse system on `ℕᵒᵖ` used for a different
localization API.

@stack 0913
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape ModuleCat Set
open scoped KoszulComplex

universe u

namespace LocalizedModule.Away.Cech.Koszul

variable {R : Type u} [CommRing R]
variable {r : ℕ}

/-! ### Stages and their complementary grading -/

/-- The standard exterior basis on the finite coordinate module. -/
@[stacks 0913 "exterior basis for the powered Koszul system"]
noncomputable abbrev exteriorBasis (p : ℕ) :
    Module.Basis (powersetCard (Fin r) p) R (⋀[R]^p (Fin r → R)) :=
  (Pi.basisFun R (Fin r)).exteriorPower p

/-- Lemma 15.29.6 (Stacks `0913`): the complementary-product map in exterior degree `r - p`. -/
@[stacks 0913 "complementary-product exterior transition"]
noncomputable def complementStep (f : Fin r → R) (p : ℕ) :
    ⋀[R]^(r - p) (Fin r → R) →ₗ[R] ⋀[R]^(r - p) (Fin r → R) :=
  Module.Basis.constr (exteriorBasis (r - p)) R
    (fun s ↦ (Finset.prod s.1ᶜ f) • exteriorBasis (r - p) s)

/-! ### The comparison cocone -/

/-- The arrow whose Cech conerve supplies the positive degrees of the extended complex. -/
@[stacks 0913 "localization arrow for the extended Cech complex"]
noncomputable abbrev ringArrow (f : Fin r → R) : Arrow (ModuleCat R) :=
  Arrow.mk (ModuleCat.ofHom (LocalizedModule.Away.Cech.familyMap R f))

/-- The positive-degree term of the Cech conerve. -/
@[stacks 0913 "positive-degree Cech conerve term"]
noncomputable abbrev cechTerm (f : Fin r → R) (p : ℕ) : ModuleCat R :=
  (ringArrow f).cechConerve.obj (SimplexCategory.mk p)

/-- The exponent appearing in one branch of the stage-to-Cech comparison. -/
@[stacks 0913 "branch exponent in the stage-to-Cech comparison"]
noncomputable def branchNumerator (f : Fin r → R) (n p : ℕ)
    (s : powersetCard (Fin r) p) (k : Fin p) : R :=
  Finset.prod (Finset.univ.erase k)
    (fun l ↦ f (powersetCard.ofFinEmbEquiv.symm s l) ^ (n + 1))

/-- The canonical coprojection from a localization factor into a Cech-conerve degree. -/
@[stacks 0913 "Cech branch coprojection"]
noncomputable abbrev cechBranchHom (f : Fin r → R) (p : ℕ) (k : Fin (p + 1)) :
    ModuleCat.of R (∀ i : Fin r, LocalizedModule.Away (f i) R) ⟶ cechTerm f p :=
  CategoryTheory.Arrow.cechConerve.ι (ringArrow f) (SimplexCategory.mk p) k

/-- The top exterior-degree augmentation used in cochain degree zero. -/
@[stacks 0913 "degree-zero augmentation in the Koszul-Cech comparison"]
noncomputable def degreeZeroMap :
    ⋀[R]^r (Fin r → R) →ₗ[R] R :=
  (exteriorBasis r).constr R (fun _ ↦ (1 : R))

end LocalizedModule.Away.Cech.Koszul

end
