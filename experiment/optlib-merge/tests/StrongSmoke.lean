import ReasLib.Analysis.Convex.StrongConvex
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Set E} {f : E → ℝ}

-- Negative parameters are allowed; no completeness is required.
example (hf : ConvexOn ℝ s f) (z : E) :
    StrongConvexOn s (-2) (fun u ↦ f u - ‖u-z‖^2) := by
  simpa using hf.strongConvexOn_add_quadratic (-2) z

-- The proximal objective is the original m=1 centered specialization.
example (hf : ConvexOn ℝ s f) (z : E) :
    StrongConvexOn s 1 (fun u ↦ f u + ‖u-z‖^2/2) := by
  convert hf.strongConvexOn_add_quadratic 1 z using 1
  funext u
  ring

-- Strong monotonicity iff keeps an arbitrary real parameter.
example {m : ℝ} {g : E → E →L[ℝ] ℝ} (hs : Convex ℝ s)
    (hg : ∀ x ∈ s, HasFDerivAt f (g x) x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s, m*‖x-y‖^2 ≤ (g x-g y) (x-y) :=
  strongConvexOn_iff_monotone_fderiv hs hg

-- A point derivative suffices, even if no global derivative is provided.
example {m : ℝ} {x y : E} {g : E →L[ℝ] ℝ} (hf : StrongConvexOn s m f)
    (hg : HasFDerivAt f g x) (hx : x∈s) (hy : y∈s) :
    f x + g (y-x) + m/2*‖y-x‖^2 ≤ f y :=
  hf.firstOrder_of_hasFDerivAt hg hx hy

-- Zero parameter gives ordinary support.
example {x y : E} {g : E →L[ℝ] ℝ} (hf : ConvexOn ℝ s f)
    (hg : HasFDerivAt f g x) (hx : x∈s) (hy : y∈s) :
    f x + g (y-x) ≤ f y := by
  have hs : StrongConvexOn s 0 f := strongConvexOn_zero.mpr hf
  simpa using hs.firstOrder_of_hasFDerivAt hg hx hy

-- The two prox consumers compose without a source theorem or CompleteSpace.
example (hf : ConvexOn ℝ s f) (z x y : E)
    (hx : IsMinOn (fun u ↦ f u + ‖u-z‖^2/2) s x)
    (hy : IsMinOn (fun u ↦ f u + ‖u-z‖^2/2) s y)
    (hxs : x∈s) (hys : y∈s) : x=y := by
  have hsc : StrongConvexOn s 1 (fun u ↦ f u + ‖u-z‖^2/2) := by
    convert hf.strongConvexOn_add_quadratic 1 z using 1
    funext u
    ring
  exact (hsc.strictConvexOn (by norm_num)).eq_of_isMinOn hx hy hxs hys
