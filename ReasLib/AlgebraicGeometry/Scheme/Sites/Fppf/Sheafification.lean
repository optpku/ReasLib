/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf

/-!
# Fppf sheafification in the universe of the presheaf

Presented affine covers give a double-plus construction valued in the original universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FppfSheafification

/-- A finitely presented algebra over the sections of an open of a scheme, encoded by a
finite generating set and a finite list of polynomial relations. -/
structure PresentedAlgebra {X : Scheme.{u}} (U : X.Opens) where
  /-- The number of polynomial generators. -/
  nvars : ℕ
  /-- The number of relations. -/
  nrels : ℕ
  /-- The relations as polynomials in `nvars` variables over `Γ(X, U)`. -/
  rels : Fin nrels → MvPolynomial (Fin nvars) Γ(X, U)

/-- The trivial finitely presented algebra `Γ(X, U)` itself. -/
def PresentedAlgebra.trivial {X : Scheme.{u}} (U : X.Opens) : PresentedAlgebra U where
  nvars := 0
  nrels := 0
  rels := fun i ↦ i.elim0

/-- Base change of a presented algebra along a ring map on sections. -/
def PresentedAlgebra.map {X Y : Scheme.{u}} {U : X.Opens} {V : Y.Opens}
    (A : PresentedAlgebra U) (φ : Γ(X, U) ⟶ Γ(Y, V)) : PresentedAlgebra V where
  nvars := A.nvars
  nrels := A.nrels
  rels i := MvPolynomial.map φ.hom (A.rels i)

/-- The Type-`u` coefficient ring of a presented algebra over an open. -/
def presentedRing {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    CommRingCat.{u} :=
  .of (MvPolynomial (Fin A.nvars) Γ(X, U) ⧸ Ideal.span (Set.range A.rels))

/-- `presentedRing A` is the quotient of the polynomial ring by the presented relations. -/
theorem presentedRing_eq {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedRing A =
      .of (MvPolynomial (Fin A.nvars) Γ(X, U) ⧸ Ideal.span (Set.range A.rels)) :=
  rfl

/-- The spectrum of a presented algebra over an open. -/
def presentedSpec {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) : Scheme.{u} :=
  Spec (presentedRing A)

/-- `presentedSpec A` is `Spec` of `presentedRing A`. -/
theorem presentedSpec_eq {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedSpec A = Spec (presentedRing A) :=
  rfl

/-- The ring map `Γ(X, U) ⟶ presentedRing A` sending variables to the generators. -/
def presentedRingHomFromGamma {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    CommRingCat.of Γ(X, U) ⟶ presentedRing A :=
  CommRingCat.ofHom
    ((Ideal.Quotient.mk (Ideal.span (Set.range A.rels))).comp
      (MvPolynomial.C : Γ(X, U) →+* MvPolynomial (Fin A.nvars) Γ(X, U)))

/-- The morphism `Spec (presentedRing A) ⟶ Spec Γ(X, U)` induced by the structure map. -/
def presentedToGamma {X : Scheme.{u}} {U : X.Opens} (A : PresentedAlgebra U) :
    presentedSpec A ⟶ Spec (CommRingCat.of Γ(X, U)) :=
  Spec.map (presentedRingHomFromGamma A)

/-- The morphism `Spec (presentedRing A) ⟶ X` through an affine open `U`. -/
def presentedHom {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (A : PresentedAlgebra U) : presentedSpec A ⟶ X :=
  presentedToGamma A ≫ Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫ hU.fromSpec

/-- `presentedHom hU A` factors as the structure map of the presented algebra followed by
`hU.fromSpec`. -/
theorem presentedHom_eq {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (A : PresentedAlgebra U) :
    presentedHom hU A =
      presentedToGamma A ≫ Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫
        hU.fromSpec :=
  rfl

/-- The presented spectrum as a scheme over `S`. -/
def presentedOver {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) : Over S :=
  Over.mk (presentedHom hU A ≫ T.hom)

/-- The structure morphism `presentedOver T hU A ⟶ T`. -/
def presentedOverHom {S : Scheme.{u}} (T : Over S) {U : T.left.Opens}
    (hU : IsAffineOpen U) (A : PresentedAlgebra U) :
    presentedOver T hU A ⟶ T :=
  Over.homMk (presentedHom hU A) rfl

/-- An fppf matching family of sections of a Type-`u` presheaf: a jointly surjective family of
finitely presented flat morphisms `Spec A_U ⟶ T` from presented algebras over affine opens of
`T`, together with compatible sections of `F`. -/
structure FppfMatching {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (T : Over S) where
  /-- The affine opens of `T` equipped with presented algebras. -/
  pieces : Set (Σ U : T.left.Opens, PresentedAlgebra U)
  /-- Each supporting open is affine. -/
  isAffine : ∀ p ∈ pieces, IsAffineOpen p.1
  /-- Each presented structure morphism is flat. -/
  isFlat : ∀ p (hp : p ∈ pieces), AlgebraicGeometry.Flat (presentedHom (isAffine p hp) p.2)
  /-- Each presented structure morphism is locally of finite presentation. -/
  isLocallyOfFinitePresentation :
    ∀ p (hp : p ∈ pieces),
      AlgebraicGeometry.LocallyOfFinitePresentation (presentedHom (isAffine p hp) p.2)
  /-- The presented spectra jointly cover `T`. -/
  covers : ∀ x : T.left, ∃ p, ∃ hp : p ∈ pieces, ∃ y, presentedHom (isAffine p hp) p.2 y = x
  /-- The section of `F` on each presented covering piece. -/
  val : ∀ p (hp : p ∈ pieces), F.obj (op (presentedOver T (isAffine p hp) p.2))
  /-- The family is compatible on overlaps of covering pieces. -/
  compatible : ∀ {p q} (hp : p ∈ pieces) (hq : q ∈ pieces) {W : Over S}
    (a : W ⟶ presentedOver T (isAffine p hp) p.2)
    (b : W ⟶ presentedOver T (isAffine q hq) q.2),
    a ≫ presentedOverHom T (isAffine p hp) p.2 =
        b ≫ presentedOverHom T (isAffine q hq) q.2 →
      F.map a.op (val p hp) = F.map b.op (val q hq)

/-- The pieces of the pullback of an fppf matching family along `f : T' ⟶ T`. -/
def FppfMatching.restrictPieces {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T) :
    Set (Σ U : T'.left.Opens, PresentedAlgebra U) :=
  { q | ∃ p ∈ s.pieces, ∃ (_ : IsAffineOpen q.1) (hle : q.1 ≤ f.left ⁻¹ᵁ p.1),
      q.2 = p.2.map (f.left.appLE p.1 q.1 hle) }

/-- Membership in a restricted fppf matching family unpacks to a presented piece of the
original family together with an affine open of the source contained in the preimage. -/
theorem FppfMatching.mem_restrictPieces {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} :
    q ∈ s.restrictPieces f ↔
      ∃ p ∈ s.pieces, ∃ (_ : IsAffineOpen q.1) (hle : q.1 ≤ f.left ⁻¹ᵁ p.1),
        q.2 = p.2.map (f.left.appLE p.1 q.1 hle) :=
  Iff.rfl

/-- The affine-open witness extracted from membership in a restricted matching family. -/
def FppfMatching.restrictIsAffine {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    IsAffineOpen q.1 :=
  Exists.choose (Exists.choose_spec hq).2

/-- The original piece extracted from membership in a restricted matching family. -/
def FppfMatching.restrictPiece {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    Σ U : T.left.Opens, PresentedAlgebra U :=
  Exists.choose hq

/-- The original piece of a restricted matching family lies in the original family. -/
def FppfMatching.restrictPiece_mem {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    s.restrictPiece f hq ∈ s.pieces :=
  (Exists.choose_spec hq).1

/-- The inclusion of a restricted affine open in the preimage of the original open. -/
def FppfMatching.restrictLE {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    q.1 ≤ f.left ⁻¹ᵁ (s.restrictPiece f hq).1 :=
  Exists.choose (Exists.choose_spec (Exists.choose_spec hq).2)

/-- The restricted presentation is the coefficient-wise base change of the original
presentation. -/
def FppfMatching.restrictPiece_map {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {T T' : Over S} (f : T' ⟶ T) (s : FppfMatching F T)
    {q : Σ U : T'.left.Opens, PresentedAlgebra U} (hq : q ∈ s.restrictPieces f) :
    q.2 = (s.restrictPiece f hq).2.map
      (f.left.appLE (s.restrictPiece f hq).1 q.1 (s.restrictLE f hq)) :=
  Exists.choose_spec (Exists.choose_spec (Exists.choose_spec hq).2)

/-- Affine opens of `T` with the trivial presented algebra, as fppf covering pieces. -/
def FppfMatching.trivialPieces {S : Scheme.{u}} (T : Over S) :
    Set (Σ U : T.left.Opens, PresentedAlgebra U) :=
  (fun U : T.left.Opens ↦ (⟨U, PresentedAlgebra.trivial U⟩ : Σ U, PresentedAlgebra U)) ''
    {U | IsAffineOpen U}

/-- A piece in `trivialPieces T` is supported on an affine open. -/
def FppfMatching.trivialPieces_isAffine {S : Scheme.{u}} {T : Over S}
    {p : Σ U : T.left.Opens, PresentedAlgebra U} (hp : p ∈ FppfMatching.trivialPieces T) :
    IsAffineOpen p.1 :=
  (congrArg (fun q : Σ U : T.left.Opens, PresentedAlgebra U ↦ q.1)
      (Exists.choose_spec ((Set.mem_image _ {U | IsAffineOpen U} p).mp hp)).2) ▸
    (Exists.choose_spec ((Set.mem_image _ {U | IsAffineOpen U} p).mp hp)).1

/-- Two fppf matching families of `F` on `T` agree on a common fppf refinement when
there is a jointly covering family of presented algebras over affine opens of `T`,
indexed through a piece of each family, each of whose structure morphisms to `T` is
flat and locally of finite presentation, that pull the two families back to equal
sections of `F`. The refinement cannot be an arbitrary jointly surjective family of
schemes over `T`: a non-flat thickening such as `Spec k ⟶ Spec k[ε]` is excluded. -/
def FppfMatching.Agree {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (s t : FppfMatching F T) : Prop :=
  ∃ (ι : Type u) (U : ι → T.left.Opens) (A : ∀ i, PresentedAlgebra (U i))
    (hU : ∀ i, IsAffineOpen (U i))
    (p : ι → Σ V : T.left.Opens, PresentedAlgebra V)
    (q : ι → Σ V : T.left.Opens, PresentedAlgebra V)
    (hp : ∀ i, p i ∈ s.pieces) (hq : ∀ i, q i ∈ t.pieces)
    (fp : ∀ i,
      presentedOver T (hU i) (A i) ⟶
        presentedOver T (s.isAffine (p i) (hp i)) (p i).2)
    (fq : ∀ i,
      presentedOver T (hU i) (A i) ⟶
        presentedOver T (t.isAffine (q i) (hq i)) (q i).2),
    (∀ i, AlgebraicGeometry.Flat (presentedHom (hU i) (A i))) ∧
      (∀ i,
        AlgebraicGeometry.LocallyOfFinitePresentation
          (presentedHom (hU i) (A i))) ∧
      (∀ i,
        fp i ≫ presentedOverHom T (s.isAffine (p i) (hp i)) (p i).2 =
          presentedOverHom T (hU i) (A i)) ∧
      (∀ i,
        fq i ≫ presentedOverHom T (t.isAffine (q i) (hq i)) (q i).2 =
          presentedOverHom T (hU i) (A i)) ∧
      (∀ x : T.left, ∃ i y, presentedHom (hU i) (A i) y = x) ∧
        ∀ i, F.map (fp i).op (s.val (p i) (hp i)) =
          F.map (fq i).op (t.val (q i) (hq i))

/-- The covering arrows of an fppf matching family. -/
def FppfMatching.arrow {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {T : Over S}
    (s : FppfMatching F T) (p : s.pieces) :
    presentedOver T (s.isAffine p.1 p.2) p.1.2 ⟶ T :=
  presentedOverHom T (s.isAffine p.1 p.2) p.1.2

end AlgebraicGeometry.Scheme.FppfSheafification
