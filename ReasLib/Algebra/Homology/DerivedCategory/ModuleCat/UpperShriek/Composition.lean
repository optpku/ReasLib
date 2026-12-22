/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Functoriality
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.UpperShriek.BaseChange
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.CategoryTheory.NatTrans.IsIso
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Composing polynomial maps for upper shriek

Given polynomial presentations of successive ring maps $A → B → C$, the two blocks of
variables give an iterated polynomial ring over $A$. Extending its coefficients along the
first presentation gives the polynomial ring over $B$ used in the second presentation.
The second presentation then yields a map from the iterated polynomial ring to $C$.

The equivalence between the iterated ring and the polynomial ring in the combined block
of variables gives a single polynomial map over $A$ with target $C$.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right
open DerivedCategory.TStructure

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek.Presentation

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable {a : A →+* B} {b : B →+* C}

section Composition

variable (p : Presentation a) (q : Presentation b)

-- Local instance justification (noncanonical choice): the explicit presentation `p` uniquely fixes the intermediate polynomial-algebra structure on `B` used throughout this section.
local instance compositionPresentationAlgebra : Algebra (MvPolynomial (Fin p.n) A) B :=
  p.map.toAlgebra

/-- The polynomial base-change tensor product is canonically the polynomial algebra over `B`. -/
noncomputable def compositionBaseChangeEquiv :
    (MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A) ⊗[MvPolynomial (Fin p.n) A] B) ≃ₐ[B]
      MvPolynomial (Fin q.n) B :=
  (Algebra.TensorProduct.commRight (MvPolynomial (Fin p.n) A) B
      (MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A))).symm.trans
    (MvPolynomial.algebraTensorAlgEquiv (MvPolynomial (Fin p.n) A) B)

/-- The canonical identification of a polynomial ring in two finite blocks of variables with
an iterated polynomial ring, with the variables for `q` in the outer block. -/
noncomputable def polynomialCompEquiv :
    MvPolynomial (Fin (p.n + q.n)) A ≃ₐ[A]
      MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A) :=
  (MvPolynomial.renameEquiv A finSumFinEquiv.symm).trans
    ((MvPolynomial.renameEquiv A (Equiv.sumComm (Fin p.n) (Fin q.n))).trans
      (MvPolynomial.sumAlgEquiv A (Fin q.n) (Fin p.n)))

/-- The iterated polynomial map sends the base-changed polynomial algebra through `q`. -/
noncomputable def iteratedCompMap :
    MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A) →+* C :=
  (q.map.comp (compositionBaseChangeEquiv p q).toRingEquiv.toRingHom).comp
    (Algebra.TensorProduct.includeLeft :
      MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A) →ₐ[MvPolynomial (Fin p.n) A]
        MvPolynomial (Fin q.n) (MvPolynomial (Fin p.n) A) ⊗[
          MvPolynomial (Fin p.n) A] B).toRingHom

/-- The composite polynomial map sends the flattened two blocks of variables through the
iterated presentation map. -/
noncomputable def compMap :
    MvPolynomial (Fin (p.n + q.n)) A →+* C :=
  (iteratedCompMap p q).comp (polynomialCompEquiv p q).toRingHom

end Composition

end CategoryTheory.ModuleCat.UpperShriek.Presentation
