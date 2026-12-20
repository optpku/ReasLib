/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.SetTheory.Cardinal.Order
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Finite-cover lifting for maps of covariant set-valued functors

The predicate in this file records that the image of a section under a natural
transformation can be lifted through one member of every finite covering
family.  It is formulated using the fixed-target family owner
`SemiRepresentableFamily.Over`.
-/

@[expose] public section

open CategoryTheory

universe q u v w w'

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C]
variable {p q : C ⥤ Type w} {J : GrothendieckTopology C}

/-- `η` lifts `x` through the fixed-target family `𝒰` when its image is the restriction of a
section in one member of that family.  The covering-family index may live in a universe
independent of the values of `p` and `q`. -/
def CoverLift (η : p ⟶ q) {W : C}
    (𝒰 : SemiRepresentableFamily.Over.{w'} W) (x : p.obj W) : Prop :=
  ∃ i : 𝒰.index, ∃ y : q.obj (𝒰.obj i).left,
    q.map (𝒰.obj i).hom y = η.app W x

/-- `η` has finite-cover lifts for `J` when every element in its image locally comes from a
member of each finite covering family. -/
def FiniteCoverLifts (η : p ⟶ q) (J : GrothendieckTopology C) : Prop :=
  ∀ {W : C} (𝒰 : SemiRepresentableFamily.Over.{w'} W) [Finite 𝒰.index]
    (_ : 𝒰.toSieve ∈ J W) (x : p.obj W), η.CoverLift 𝒰 x

namespace CoverLift

variable {η : p ⟶ q}

end CoverLift

namespace FiniteCoverLifts

variable {η : p ⟶ q}

end FiniteCoverLifts

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C]
variable {p : C ⥤ Type w} {J : GrothendieckTopology C}

/-- `p` has finite-cover lifts for `J` when every element of `p` locally lifts through one member
of each finite covering family. Unlike `NatTrans.FiniteCoverLifts`, this is a property of the
target functor itself, so it is suitable for constructing a point from that functor. -/
def FiniteCoverLifts (p : C ⥤ Type w) (J : GrothendieckTopology C) : Prop :=
  ∀ {W : C} (𝒰 : SemiRepresentableFamily.Over.{w'} W) [Finite 𝒰.index]
    (_ : 𝒰.toSieve ∈ J W) (x : p.obj W),
      ∃ i : 𝒰.index, ∃ y : p.obj (𝒰.obj i).left,
        p.map (𝒰.obj i).hom y = x

namespace FiniteCoverLifts

end FiniteCoverLifts

/- Namespace for concrete finite-cover lifting obligations. -/
namespace CoverLift

/-- A concrete finite-cover lifting obligation for a covariant set-valued
functor. The cover is stored with canonical `Fin n` indexing so the request
can be scheduled without retaining an arbitrary finite index universe. -/
@[stacks 00YP "finite-cover lifting request"]
structure Request (J : GrothendieckTopology C) (p : C ⥤ Type w) where
  /-- The object at which the local lifting is requested. -/
  W : C
  /-- The cardinality of the stored finite cover. -/
  n : ℕ
  /-- The arrows in the canonically finite-indexed cover. -/
  obj : Fin n → CategoryTheory.Over W
  /-- The stored finite family generates a `J`-covering sieve. -/
  h𝒰 : (SemiRepresentableFamily.Over.toSieve
    ({ index := Fin n, obj := obj } : SemiRepresentableFamily.Over.{0} W)) ∈ J W
  /-- The section to be lifted locally. -/
  f : p.obj W

namespace Request

/-- The finite covering family carried by a finite-cover lifting request. -/
abbrev cover (r : Request J p) : SemiRepresentableFamily.Over.{0} r.W where
  index := Fin r.n
  obj := r.obj

/-- Form the canonical finite-indexed request represented by an arbitrary finite covering
family.  The source family is reindexed through `finReindex`, so the request stores concrete
finite data without retaining the family's original index universe. -/
noncomputable def ofFamily {W : C}
    (𝒰 : SemiRepresentableFamily.Over.{w'} W) [Finite 𝒰.index]
    (h𝒰 : 𝒰.toSieve ∈ J W) (f : p.obj W) : Request J p where
  W := W
  n := Nat.card 𝒰.index
  obj := (SemiRepresentableFamily.Over.finReindex 𝒰).obj
  h𝒰 := Eq.mpr
    (congrArg (fun R => R ∈ J W) (SemiRepresentableFamily.Over.finReindex_toSieve 𝒰)) h𝒰
  f := f

/-- The cover stored by `ofFamily` is the canonical finite reindexing of its input family. -/
@[simp]
theorem ofFamily_cover {W : C}
    (𝒰 : SemiRepresentableFamily.Over.{w'} W) [Finite 𝒰.index]
    (h𝒰 : 𝒰.toSieve ∈ J W) (f : p.obj W) :
    (ofFamily 𝒰 h𝒰 f).cover = SemiRepresentableFamily.Over.finReindex 𝒰 := rfl

/-- A finite-cover lifting request is realized when its stored section lifts
through one arrow of its stored cover. -/
def is_realized (r : Request J p) : Prop :=
  ∃ i : r.cover.index, ∃ y : p.obj (r.cover.obj i).left,
    p.map (r.cover.obj i).hom y = r.f

/-- Transport a finite-cover lifting request along a natural transformation. -/
def map (r : Request J p) {q : C ⥤ Type w} (η : p ⟶ q) :
    Request J q where
  W := r.W
  n := r.n
  obj := r.obj
  h𝒰 := r.h𝒰
  f := η.app r.W r.f

/-- `r` is solved by `η` when the transported request is realized in the
target functor.  This packages the recurring refinement-stage condition
without committing to a particular presentation of the source or target
inverse system. -/
def is_solved_by (r : Request J p) {q : C ⥤ Type w} (η : p ⟶ q) : Prop :=
  (r.map η).is_realized

end Request

/-! The scheduling layer only uses the concrete request type.  It deliberately lives beside that
type rather than in a Chapter-specific transfinite-recursion module. -/
namespace Request

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C} {p : C ⥤ Type w}

/-! A schedule is a canonical small code type for requests. Its universe is an explicit part of
the API, so a downstream transfinite construction may choose its own indexing universe. -/
namespace Schedule

variable {q}

/-- A canonical request-code type in any universe in which the concrete request type is small. -/
abbrev model (p : C ⥤ Type w) [UnivLE.{max u v w, q}] : Type q :=
  Shrink.{q} (Request J p)

/-- Decode a canonical request code to the corresponding concrete request. -/
noncomputable def decode (p : C ⥤ Type w) [UnivLE.{max u v w, q}] :
    model (J := J) p → Request J p :=
  (equivShrink (Request J p)).symm

/-- A chosen well-order of the request codes. -/
noncomputable def well_order (p : C ⥤ Type w) [UnivLE.{max u v w, q}] :
    model (J := J) p → model (J := J) p → Prop :=
  WellOrderingRel

end Schedule
end Request
end CoverLift

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans.FiniteCoverLifts

variable {C : Type u} [Category.{v} C]
variable {p q : C ⥤ Type w} {J : GrothendieckTopology C}

end CategoryTheory.NatTrans.FiniteCoverLifts
