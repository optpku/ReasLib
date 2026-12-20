/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Category/Grp/AB.lean
  StacksCore/CategoryTheory/Abelian/Refinements.lean
  StacksCore/CategoryTheory/Balanced.lean
  StacksCore/CategoryTheory/Bicategory.lean
  StacksCore/CategoryTheory/EpiMono.lean
  StacksCore/CategoryTheory/GradedObject/Monoidal.lean
  StacksCore/CategoryTheory/Monoidal/Preadditive.lean
  StacksCore/CategoryTheory/ObjectProperty/ContainsZero.lean
  StacksCore/CategoryTheory/Preadditive/Basic.lean
  StacksCore/CategoryTheory/Simple.lean
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Simple
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for categories, functors and additive structures -/

add_to_stacks 003H CategoryTheory.Bicategory.Strict

add_to_stacks 003L "An adjoint equivalence in a bicategory, denoted `X ≌ Y`."
  CategoryTheory.Bicategory.Equivalence
add_to_stacks 003L "A constructor for adjoint equivalences from the data of plain equivalences."
  CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit

add_to_stacks 003N "Pseudofunctors between bicategories." CategoryTheory.Pseudofunctor
add_to_stacks 003N "The instance giving every strict bicategory the structure of a category. A
  functor from a category to a bicategory in the sense of this stacks tag is simply a functor
  with respect to this instance." CategoryTheory.StrictBicategory.category
add_to_stacks 003N "Type synonym for the locally discrete 2-category corresponding to a
  category. A pseudofunctor from a category to a bicategory in the sense of this stacks tag is
  simply a pseudofunctor out of this type synonym." CategoryTheory.LocallyDiscrete
add_to_stacks 003N "A constructor for pseudofunctors out of a 1-category."
  CategoryTheory.LocallyDiscrete.mkPseudofunctor

add_to_stacks 010C CategoryTheory.isIso_iff_mono_and_epi
add_to_stacks 010C CategoryTheory.Preadditive.mono_iff_isZero_kernel
add_to_stacks 010C CategoryTheory.Preadditive.epi_iff_isZero_cokernel

add_to_stacks 02MO "Weak Serre classes, part (2)." CategoryTheory.ObjectProperty.IsWeakSerreClass

add_to_stacks 02MR "The kernel of `F` is the full subcategory of objects `X`
  for which `F.obj X` is zero." CategoryTheory.Functor.kernel

add_to_stacks 04B0 instPreservesHomologyFunctorAddCommGrpCatColim
add_to_stacks 04B0 instAB5AddCommGrpCat

add_to_stacks 08LR CategoryTheory.mono_iff_isPullback
add_to_stacks 08LR CategoryTheory.epi_iff_isPushout

add_to_stacks 08N5 CategoryTheory.ShortComplex.exact_iff_exact_up_to_refinements

add_to_stacks 0FCE CategoryTheory.Simple

add_to_stacks 0FFX "the monoidal structure — tensor, unit, associator and unitors — for any
  `AddMonoid` grading with decidable equality and any monoidal category with an initial object
  and the coproducts the degreewise tensor product needs, preserved by tensoring on either side"
  CategoryTheory.GradedObject.monoidalCategory
add_to_stacks 0FFX "the sign-free commutativity constraint, which of the tag's two is the one it
  says it will *not* usually use; needs an `AddCommMonoid` grading and a symmetric `C`. The
  signed constraint the tag prefers is not in Mathlib for graded objects"
  CategoryTheory.GradedObject.symmetricCategory

add_to_stacks 0FNA "the additivity condition; the additive category is unbundled"
  CategoryTheory.MonoidalPreadditive
add_to_stacks 0FNA "`⊗` is an additive functor in the left variable"
  CategoryTheory.tensorLeft_additive
add_to_stacks 0FNA "`⊗` is an additive functor in the right variable"
  CategoryTheory.tensorRight_additive
