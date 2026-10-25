import ReasLib
import experiment.«optlib-merge».tests.ProxViewsRecovery
noncomputable section
open Set InnerProductSpace
open OptlibRecovery.ProxViews

example {E:Type*} [NormedAddCommGroup E] (f:E→ℝ) (x u:E) :
    u∈prox[f.toEReal] x ↔ IsMinOn (fun v=>f v+‖v-x‖^2/2) univ u :=
  mem_prox_toEReal_iff f x u

example (f:ℝ→ℝ) (x u:ℝ) : prox_prop f x u ↔u∈prox[f.toEReal] x :=
  prox_prop_iff f x u

example {E:Type*} [NormedAddCommGroup E] (f:E→ℝ) (x:E) :
    prox_set f x=prox[f.toEReal] x := prox_set_eq f x

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q:E} (f:E→ℝ) (x:E) (hf:ConvexOn ℝ univ f)
    (hp:prox_prop f x p) (hq:prox_prop f x q) : p=q :=
  prox_unique_of_convex f x hf hp hq

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s:Set E) (x:E) (hs:Convex ℝ s) : ConvexOn ℝ s (fun u=>‖u-x‖^2/2) :=
  convex_of_norm_sq x hs

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f:E→ℝ) (x:E) : innerProductSubdifferentialWithinAt f univ x=innerProductSubdifferentialAt f x :=
  innerProductSubdifferentialWithinAt_univ f x

example (f:ℝ→ℝ) (a x z:ℝ) :
    prox_prop (fun u=>(f ((-2:ℝ) • u+a))) x z ↔
      prox_prop ((-2:ℝ)^2 • f) ((-2:ℝ) • x+a) ((-2:ℝ) • z+a) :=
  proximal_shift a (by norm_num) f z

example (f:ℝ→ℝ) (x z:ℝ) :
    prox_prop (fun u=>(2:ℝ) • f ((2:ℝ)⁻¹ • u)) x z ↔
      prox_prop ((2:ℝ)⁻¹ • f) ((2:ℝ)⁻¹ • x) ((2:ℝ)⁻¹ • z) :=
  proximal_scale (by norm_num) f z

example (f:ℝ→ℝ) (a x z:ℝ) :
    prox_prop (fun u=>f u+inner ℝ a u) x z ↔prox_prop f (x-a) z :=
  proximal_add_linear a f z

example (f:ℝ→ℝ) (a x z:ℝ) :
    prox_prop (fun u=>f u+(3:ℝ)/2*‖u-a‖^2) x z ↔
      prox_prop ((1/((3:ℝ)+1)) • f) ((1/((3:ℝ)+1)) • (x+(3:ℝ) • a)) z :=
  proximal_add_sq a (by norm_num) f z
