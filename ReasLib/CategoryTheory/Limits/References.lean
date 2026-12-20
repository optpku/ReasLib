/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/CofilteredSystem.lean
  StacksCore/CategoryTheory/ConnectedLimits.lean
  StacksCore/CategoryTheory/DirectedLimits.lean
  StacksCore/CategoryTheory/IsFinitelyPresentable.lean
  StacksCore/CategoryTheory/Limits/Preserves/Shapes/Zero.lean
  StacksCore/CategoryTheory/Limits/Shapes/Countable.lean
  StacksCore/CategoryTheory/Limits/Shapes/Equalizers.lean
  StacksCore/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Kernels.lean
  StacksCore/CategoryTheory/Limits/Shapes/ZeroObjects.lean
  StacksCore/CategoryTheory/SpecificLimits.lean
  StacksCore/CategoryTheory/Yoneda.lean
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Category.PartOrd
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Directed
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for limits, colimits and representability -/

add_to_stacks 001N "Contravariant functors from `C` to `D` are just functors `Cᵒᵖ ⥤ D` or `C ⥤
  Dᵒᵖ`. Usually the former form is preferred." CategoryTheory.Functor
add_to_stacks 001N "Turn one representation of a contravariant functor into another"
  CategoryTheory.Functor.leftOp
add_to_stacks 001N "Turn one representation of a contravariant functor into another"
  CategoryTheory.Functor.rightOp

add_to_stacks 001Q "Predicate stating that a functor is represented by a given object"
  CategoryTheory.Functor.IsRepresentedBy
add_to_stacks 001Q "Structure exhibiting a functor as represented by a given object"
  CategoryTheory.Functor.RepresentableBy

add_to_stacks 001S "A product is a limiting binary fan, so this in combination with `IsLimit`
  covers binary products. API specific to binary products is provided in the namespace
  `BinaryFan.IsLimit`, while API that holds more generally (like uniqueness up to isomorphism)
  is provided in the namespace `IsLimit`." CategoryTheory.Limits.BinaryFan
add_to_stacks 001S "A constructor for `IsLimit` using the usual data of a binary product"
  CategoryTheory.Limits.BinaryFan.IsLimit.mk
add_to_stacks 001S "Prop-valued typeclass stating that two objects have a product"
  CategoryTheory.Limits.HasBinaryProduct
add_to_stacks 001S "A choice of product, when one exists" CategoryTheory.Limits.prod

add_to_stacks 0026 CategoryTheory.IsPushout

add_to_stacks 0028 "An equalizer is a limiting fork, so this in combination with `IsLimit`
  covers equalizers. API specific to equalizers is provided in the namespace `Fork.IsLimit`,
  while API that holds more generally (like uniqueness up to isomorphism) is provided in the
  namespace `IsLimit`." CategoryTheory.Limits.Fork
add_to_stacks 0028 "A constructor for `IsLimit` using the usual data of an equalizer"
  CategoryTheory.Limits.Fork.IsLimit.mk
add_to_stacks 0028 "Prop-valued typeclass stating that two morphisms have an equalizer"
  CategoryTheory.Limits.HasEqualizer
add_to_stacks 0028 "A choice of equalizer, when one exists" CategoryTheory.Limits.equalizer

add_to_stacks 002A "A coequalizer is a limiting cofork, so this in combination with `IsColimit`
  covers coequalizers. API specific to coequalizers is provided in the namespace
  `Cofork.IsColimit`, while API that holds more generally (like uniqueness up to isomorphism) is
  provided in the namespace `IsColimit`." CategoryTheory.Limits.Cofork
add_to_stacks 002A "A constructor for `IsColimit` using the usual data of a coequalizer"
  CategoryTheory.Limits.Cofork.IsColimit.mk
add_to_stacks 002A "Prop-valued typeclass stating that two morphisms have a coequalizer"
  CategoryTheory.Limits.HasCoequalizer
add_to_stacks 002A "A choice of coequalizer, when one exists" CategoryTheory.Limits.coequalizer

add_to_stacks 002C "Structure exhibiting an object as initial" CategoryTheory.Limits.IsInitial
add_to_stacks 002C "Structure exhibiting an object as terminal" CategoryTheory.Limits.IsTerminal

add_to_stacks 002I "The functor that a product of a family of objects is a limit of"
  CategoryTheory.Discrete.functor
add_to_stacks 002I "Prop-valued typeclass stating that a product exists"
  CategoryTheory.Limits.HasProduct
add_to_stacks 002I "A choice of product, when one exists" CategoryTheory.Limits.piObj

add_to_stacks 002J "The functor that a coproduct of a family of objects is a colimit of"
  CategoryTheory.Discrete.functor
add_to_stacks 002J "Prop-valued typeclass stating that a coproduct exists"
  CategoryTheory.Limits.HasCoproduct
add_to_stacks 002J "A choice of coproduct, when one exists" CategoryTheory.Limits.sigmaObj

add_to_stacks 002T CategoryTheory.Over.preservesLimitsOfShape_forget_of_isConnected

add_to_stacks 0030 "The instance giving every preordered set the structure of a category.
  Inductive and inverse systems are just functors out of a poset resp. its opposite with respect
  to this." Preorder.smallCategory

add_to_stacks 0031 "A directed system is just a functor out of a nonempty directed order; this
  should not be bundled." IsDirectedOrder

add_to_stacks 0034 "Prop-valued typeclass for left exact functors"
  CategoryTheory.Limits.PreservesFiniteLimits
add_to_stacks 0034 "Prop-valued typeclass for right exact functors"
  CategoryTheory.Limits.PreservesFiniteColimits

add_to_stacks 0035 "2. => 1."
  CategoryTheory.Limits.preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts
add_to_stacks 0035 "3. => 1."
  CategoryTheory.Limits.preservesFiniteLimits_of_preservesTerminal_and_pullbacks

add_to_stacks 00D3 Preorder
add_to_stacks 00D3 PartialOrder
add_to_stacks 00D3 "Directed sets. Note that unlike stacks, mathlib does not require directed
  sets to be nonempty." IsDirectedOrder

add_to_stacks 00ZZ CategoryTheory.Limits.IsZero.isInitial
add_to_stacks 00ZZ CategoryTheory.Limits.IsZero.isTerminal

add_to_stacks 0100 CategoryTheory.Limits.IsZero

add_to_stacks 0104 CategoryTheory.Functor.map_zero

add_to_stacks 012Z "Tot exists when countable coproducts do: each antidiagonal is countable"
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable

add_to_stacks 02X6 "A presheaf of sets is just a functor `Cᵒᵖ ⥤ Type u`." CategoryTheory.Functor

add_to_stacks 04AO "A coproduct is a limiting binary cofan, so this in combination with
  `IsColimit` covers binary coproducts. API specific to binary coproducts is provided in the
  namespace `BinaryCofan.IsColimit`, while API that holds more generally (like uniqueness up to
  isomorphism) is provided in the namespace `IsColimit`." CategoryTheory.Limits.BinaryCofan
add_to_stacks 04AO "A constructor for `IsColimit` using the usual data of a binary coproduct"
  CategoryTheory.Limits.BinaryCofan.IsColimit.mk
add_to_stacks 04AO "Prop-valued typeclass stating that two objects have a product"
  CategoryTheory.Limits.HasBinaryCoproduct
add_to_stacks 04AO "A choice of coproduct, when one exists" CategoryTheory.Limits.coprod

add_to_stacks 04AR CategoryTheory.Under.preservesColimitsOfShape_forget_of_isConnected

add_to_stacks 086J nonempty_sections_of_finite_cofiltered_system

add_to_stacks 08N1 CategoryTheory.IsPushout

add_to_stacks 08N3 CategoryTheory.Limits.isIso_kernel_map_of_isPullback
add_to_stacks 08N3 CategoryTheory.Limits.isIso_cokernel_map_of_isPushout

add_to_stacks 0CN1 "The partial order quotient of a preorder." Antisymmetrization
add_to_stacks 0CN1 "The partial order quotient construction as a functor." preordToPartOrd

add_to_stacks 0E43 CategoryTheory.Limits.equalizer.ι_mono
add_to_stacks 0E43 CategoryTheory.Limits.coequalizer.π_epi

add_to_stacks 0FWX CategoryTheory.IsFinitelyPresentable

add_to_stacks 0GMN "2. => 1."
  CategoryTheory.Limits.preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts
add_to_stacks 0GMN "3. => 1."
  CategoryTheory.Limits.preservesFiniteColimits_of_preservesInitial_and_pushouts
