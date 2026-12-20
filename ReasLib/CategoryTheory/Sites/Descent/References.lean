/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Sites/Descent/DescentData.lean
  StacksCore/CategoryTheory/Sites/Descent/MorphismPresheaf.lean
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for descent data and presheaves of morphisms -/

add_to_stacks 026B "(1)" CategoryTheory.Pseudofunctor.DescentData'
add_to_stacks 026B "(2)" CategoryTheory.Pseudofunctor.DescentData'.Hom
add_to_stacks 026B "(3), the category DD(𝒰)"
  CategoryTheory.Pseudofunctor.DescentData'.instCategory

add_to_stacks 026D CategoryTheory.Pseudofunctor.DescentData.ofObj_hom

add_to_stacks 026E "(1) and (2)" CategoryTheory.Pseudofunctor.DescentData.ofObj
add_to_stacks 026E "(2), as a functor 𝒮_U ⥤ DD(𝒰)" CategoryTheory.Pseudofunctor.toDescentData
add_to_stacks 026E "(3), effectivity is `(F.toDescentData f).essImage`"
  CategoryTheory.Functor.essImage

add_to_stacks 02ZA "Remark 8.2.4 observes that a category fibred in groupoids is equivalent to
  the fibred category of a contravariant functor into groupoids, and that for the latter the
  restriction maps of the presheaf Mor(x, y) of Definition 8.2.2 need no coherence isomorphisms.
  Mathlib works in exactly that model: for a pseudofunctor from the locally discrete bicategory
  on the opposite of the base into Cat, this is the restriction map from a morphism of the fibre
  over Y to a morphism of the fibre over Y', with the coherence isomorphisms carried by
  mapComp'." CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom
add_to_stacks 02ZA "Restriction along an identity is the identity, the first half of the
  functoriality that Remark 8.2.4 says is trivial in this model."
  CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_id
add_to_stacks 02ZA "Restriction respects composition, the second half of that functoriality."
  CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom
add_to_stacks 02ZA "The presheaf Mor(x, y) itself: the presheaf on Over S whose sections over a
  morphism p : X ⟶ S are the morphisms from the pullback of M along p to the pullback of N along
  p. Assembling it is Lemma 8.2.1, which Remark 8.2.4 is a remark about; the further ingredient
  the remark cites, invariance of Mor(x, y) under an equivalence of fibred categories (Lemma
  042V), is not covered here." CategoryTheory.Pseudofunctor.presheafHom

add_to_stacks 02ZD "(1)" CategoryTheory.Pseudofunctor.DescentData.pullFunctorObj
add_to_stacks 02ZD "(2)" CategoryTheory.Pseudofunctor.DescentData.pullFunctor
add_to_stacks 02ZD "(3), with `h = h'` built in by sharing `p`"
  CategoryTheory.Pseudofunctor.DescentData.pullFunctorIso

add_to_stacks 02ZE CategoryTheory.Pseudofunctor.DescentData.pullFunctor
