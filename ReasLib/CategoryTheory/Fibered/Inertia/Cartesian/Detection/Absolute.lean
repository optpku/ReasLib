/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Relative

/-!
# Cartesian detection for absolute inertia

Lift equations and strong cartesianness in based absolute inertia are detected by
the underlying total-category arrow. These criteria supply preservation for the
forgetful functor, identity section, and absolute-inertia map.
-/

@[expose] public section

universe u v uS vS uT vT

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace BasedCategory.Inertia

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vS, uS} C}
variable {Y : BasedCategory.{vT, uT} C}

namespace Detection

namespace HomLift

/- Proof strategy: rewrite the absolute-inertia projection with `BasedCategory.inertia_p` and
apply `RelativeInertia.Detection.HomLift.iffProjection`. -/

end HomLift

namespace StronglyCartesian

/- Proof strategy: rewrite with `BasedCategory.inertia_p` and apply
`RelativeInertia.Detection.StronglyCartesian.projectionSelf.iff`. -/

end StronglyCartesian

end Detection

/- Proof strategy: use `Detection.StronglyCartesian.iffForget` in the reflecting direction and the
computation theorem for `Inertia.forget`. -/

/- Proof strategy: the section does not change the underlying arrow; apply
`Detection.StronglyCartesian.iffForget` in the lifting direction. -/

/- Proof strategy: reflect the source inertia hypothesis with
`Detection.StronglyCartesian.iffForget`, apply `hG`, rewrite the underlying mapped arrow with
`RelativeInertia.map.hom`, and lift the result with the target detection theorem. -/

end BasedCategory.Inertia

end CategoryTheory
