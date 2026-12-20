/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Sites/Adjunction.lean
  StacksCore/CategoryTheory/Sites/Cocontinuous/CocontinuousDefs.lean
  StacksCore/CategoryTheory/Sites/Cohomology/HigherDirectImage/ByInjectiveResolution.lean
  StacksCore/CategoryTheory/Sites/Continuous/ContinuousPushforward.lean
  StacksCore/CategoryTheory/Sites/Limits.lean
  StacksCore/CategoryTheory/Sites/Point/EnoughPoints.lean
  StacksCore/CategoryTheory/Sites/Point/StalkAsColimit.lean
  StacksCore/CategoryTheory/Sites/Presheaf/Functoriality/PrecompositionIso.lean
  StacksCore/CategoryTheory/Sites/Pretopology.lean
  StacksCore/CategoryTheory/Sites/Representable/MapsFromRepresentable.lean
  StacksCore/CategoryTheory/Sites/Representable/RepresentableIsSheaf.lean
  StacksCore/CategoryTheory/Sites/Representable/YonedaMapsOut.lean
  StacksCore/CategoryTheory/Sites/Sheaf.lean
  StacksCore/CategoryTheory/Sites/Sheaf/SheafOnSpaceIsSheafOnSite.lean
  StacksCore/CategoryTheory/Sites/Sheaf/SiteVersusSpace.lean
-/

module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for sites, sheaves, morphisms of sites and points -/

add_to_stacks 00VO "the site-theoretic and the classical (unique gluing) sheaf conditions for a
  `Type`-valued presheaf on a topological space coincide"
  TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types

add_to_stacks 00VQ "the inclusion of sheaves into presheaves is fully faithful, which is what it
  means for `Sh(C)` to be a full subcategory of `PSh(C)`"
  CategoryTheory.fullyFaithfulSheafToPresheaf

add_to_stacks 00W3 "the singleton sheaf: the constant sheaf on a terminal object of the value
  category, which for sheaves of sets is the presheaf with a single section over every object"
  CategoryTheory.Sheaf.terminal
add_to_stacks 00W3 "the singleton sheaf is a terminal object of the category of sheaves, i.e.
  the limit of the empty diagram of sheaves" CategoryTheory.Sheaf.isTerminalTerminal

add_to_stacks 00WI "the colimit of a diagram of sheaves, obtained by sheafifying a cocone of the
  underlying diagram of presheaves" CategoryTheory.Sheaf.sheafifyCocone
add_to_stacks 00WI "the sheafification of a presheaf colimit cocone is a colimit cocone of
  sheaves, so the colimit of a diagram of sheaves exists and is the sheafification of the
  colimit taken in presheaves" CategoryTheory.Sheaf.isColimitSheafifyCocone

add_to_stacks 00WQ "a topology is subcanonical when every representable presheaf is a sheaf for
  it" CategoryTheory.GrothendieckTopology.Subcanonical

add_to_stacks 00WX "the sheaf pushforward `u^s : Sh(D) ⥤ Sh(C)` along a continuous functor"
  CategoryTheory.Functor.sheafPushforwardContinuous
add_to_stacks 00WX "the sheafified pushforward `u_s : G ↦ (u_p G)^#`"
  CategoryTheory.Functor.sheafPullbackConstruction.sheafPullback
add_to_stacks 00WX "the sheafified pushforward is left adjoint to the sheaf pushforward"
  CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous

add_to_stacks 00XH "the restriction functor `u^p : PSh(D) ⥤ PSh(C)` is precomposition with
  `u.op`" CategoryTheory.Functor.whiskeringLeft
add_to_stacks 00XH "the functor `{}_pu : PSh(C) ⥤ PSh(D)` is right Kan extension along `u.op`"
  CategoryTheory.Functor.ran
add_to_stacks 00XH "`{}_pu` is right adjoint to `u^p`" CategoryTheory.Functor.ranAdjunction

add_to_stacks 00XJ "a functor between sites is cocontinuous when every covering of `u U` in `D`
  is refined by the image of a covering of `U` in `C`" CategoryTheory.Functor.IsCocontinuous

add_to_stacks 00YI "a morphism of points of a site is a transformation of the fibre functors in
  the opposite direction" CategoryTheory.GrothendieckTopology.Point.Hom

add_to_stacks 03AB "(1) sheafification adj" CategoryTheory.sheafificationAdjunction
add_to_stacks 03AB "(1) Yoneda" CategoryTheory.yonedaEquiv
add_to_stacks 03AB "(2) Z_G^#" CategoryTheory.Sheaf.composeAndSheafify
add_to_stacks 03AB "(2) Z_G^# ⊣ forget" CategoryTheory.Sheaf.adjunction
add_to_stacks 03AB "(3) Mor(Z_U^#, A)" CategoryTheory.Sheaf.freeYonedaHomEquiv

add_to_stacks 03AC "free preserves (-)^#"
  CategoryTheory.Sheaf.preservesSheafification_of_adjunction
add_to_stacks 03AC "Z_G^# ≅ (Z_{G^#})^#" CategoryTheory.presheafToSheafCompComposeAndSheafifyIso
add_to_stacks 03AC "free ⊣ forget on Ab" AddCommGrpCat.adj

add_to_stacks 04EH "the stalk `F_p = colim_{{(U, x)}ᵒᵖ} F(U)` of a presheaf at a point of a
  site" CategoryTheory.GrothendieckTopology.Point.presheafFiber
add_to_stacks 04EH "the canonical map `F(U) ⟶ F_p` attached to a neighbourhood `(U, x)` of the
  point" CategoryTheory.GrothendieckTopology.Point.toPresheafFiber
add_to_stacks 04EH "the canonical maps are compatible with morphisms of neighbourhoods"
  CategoryTheory.GrothendieckTopology.Point.toPresheafFiber_w

add_to_stacks 05NY "Mor_{Ab(C)}(Z_X^#, G) = G(X)" CategoryTheory.Sheaf.freeYonedaHomEquiv

add_to_stacks 071F "The canonical computation by a chosen injective resolution."
  CategoryTheory.InjectiveResolution.isoRightDerivedObj

add_to_stacks 07GE "the chaotic pretopology generates the bottom topology, in which only the
  maximal sieve covers" CategoryTheory.Pretopology.toGrothendieck_bot
add_to_stacks 07GE "sheaves on the chaotic site are the presheaves: the forgetful functor from
  sheaves for the bottom topology to presheaves is an equivalence of categories"
  CategoryTheory.sheafBotEquivalence

add_to_stacks 090F "the Yoneda bijection `Mor_{PSh(C)}(h_U, F) = F(U)`" CategoryTheory.yonedaEquiv

add_to_stacks 090I "(1) morphisms from the sheafification of a representable presheaf to a sheaf
  `F` correspond to morphisms of presheaves `h_U ⟶ F`, by the hom-equivalence of the
  sheafification adjunction" CategoryTheory.sheafificationAdjunction
add_to_stacks 090I "(2) morphisms of presheaves `h_U ⟶ F` correspond to elements of `F(U)`, by
  the Yoneda lemma" CategoryTheory.yonedaEquiv

add_to_sga "3 IV 4.4.2" "final observation" CategoryTheory.sheafBotEquivalence

add_to_sga "4 III 2.1" CategoryTheory.Functor.IsCocontinuous
