import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap04.section02
import ReasLib.Analysis.Calculus.Darboux
import ReasLib.Analysis.Calculus.DerivativeSign
import ReasLib.Analysis.Calculus.EndpointDerivative
import ReasLib.Analysis.SpecialFunctions.OscillatorySquared
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cd2b1c77a92020193d44a667



open Set Filter
open scoped Topology

section Chap04
section Section02

                                                                              
                                                                         
                                                          

def recovered_0 (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f x ≤ f c


example : @recovered_0 = (by first | exact @_root_.RelativeMaxOn | (apply _root_.RelativeMaxOn <;> assumption) | (intros; apply _root_.RelativeMaxOn <;> assumption)) := rfl
#print axioms recovered_0
abbrev RelativeMaxOn (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f x ≤ f c


def recovered_1 (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f c ≤ f x

                                                                        
                               

example : @recovered_1 = (by first | exact @_root_.RelativeMinOn | (apply _root_.RelativeMinOn <;> assumption) | (intros; apply _root_.RelativeMinOn <;> assumption)) := rfl
#print axioms recovered_1
abbrev RelativeMinOn (S : Set ℝ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0, ∀ {x}, x ∈ S → |x - c| < δ → f c ≤ f x

                                                                        
                               

lemma recovered_2 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMaxOn S f c ↔ IsLocalMaxOn f S c := by
  first
  | exact _root_.relativeMaxOn_iff_isLocalMaxOn
  | exact _root_.relativeMaxOn_iff_isLocalMaxOn (S := S) (f := f) (c := c)
  | solve | apply _root_.relativeMaxOn_iff_isLocalMaxOn <;> assumption
  | solve | symm; apply _root_.relativeMaxOn_iff_isLocalMaxOn <;> assumption

#print axioms recovered_2
alias «relativeMaxOn_iff_isLocalMaxOn» := recovered_2

lemma recovered_3 {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} :
    RelativeMinOn S f c ↔ IsLocalMinOn f S c := by
  first
  | exact _root_.relativeMinOn_iff_isLocalMinOn
  | exact _root_.relativeMinOn_iff_isLocalMinOn (S := S) (f := f) (c := c)
  | solve | apply _root_.relativeMinOn_iff_isLocalMinOn <;> assumption
  | solve | symm; apply _root_.relativeMinOn_iff_isLocalMinOn <;> assumption

#print axioms recovered_3
alias «relativeMinOn_iff_isLocalMinOn» := recovered_3

lemma recovered_4
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hf : DifferentiableAt ℝ f c)
    (hExt : RelativeMaxOn (Set.Ioo a b) f c ∨ RelativeMinOn (Set.Ioo a b) f c) :
    deriv f c = 0 := by
  first
  | exact _root_.deriv_eq_zero_of_relative_extremum
  | exact _root_.deriv_eq_zero_of_relative_extremum (f := f) (a := a) (b := b) (c := c) (hc := hc) (hf := hf) (hExt := hExt)
  | solve | apply _root_.deriv_eq_zero_of_relative_extremum <;> assumption
  | solve | symm; apply _root_.deriv_eq_zero_of_relative_extremum <;> assumption

#print axioms recovered_4
alias «deriv_eq_zero_of_relative_extremum» := recovered_4

theorem recovered_5
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hend : f a = f b) :
    ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  classical
  have hle : a ≤ b := h₁.le
  have hcompact : IsCompact (Set.Icc a b) := isCompact_Icc
  have hnonempty : (Set.Icc a b).Nonempty := ⟨a, ⟨le_rfl, hle⟩⟩
  obtain ⟨cmin, hcmin, hmin⟩ :=
    hcompact.exists_isMinOn hnonempty hcont
  obtain ⟨cmax, hcmax, hmax⟩ :=
    hcompact.exists_isMaxOn hnonempty hcont
  have hmin_on : ∀ x ∈ Set.Icc a b, f cmin ≤ f x := by
    simpa [isMinOn_iff] using hmin
  have hmax_on : ∀ x ∈ Set.Icc a b, f x ≤ f cmax := by
    simpa [isMaxOn_iff] using hmax
  have hmax_ge : f a ≤ f cmax := hmax_on _ ⟨le_rfl, hle⟩
  have hmin_le : f cmin ≤ f a := hmin_on _ ⟨le_rfl, hle⟩
  by_cases hmax_gt : f cmax > f a
  · have hne_a : cmax ≠ a := by
      intro h
      have : f cmax = f a := by simp [h]
      linarith
    have hne_b : cmax ≠ b := by
      intro h
      have : f cmax = f b := by simp [h]
      have : f cmax = f a := by simpa [hend] using this
      linarith
    have hlt_a : a < cmax := lt_of_le_of_ne hcmax.1 hne_a.symm
    have hlt_b : cmax < b := lt_of_le_of_ne hcmax.2 hne_b
    have hcmaxIoo : cmax ∈ Set.Ioo a b := ⟨hlt_a, hlt_b⟩
    have hrelmax : RelativeMaxOn (Set.Ioo a b) f cmax := by
      refine ⟨1, by norm_num, ?_⟩
      intro x hx _hxlt
      have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
      exact hmax_on x hxIcc
    have hdiff_cmax : DifferentiableAt ℝ f cmax :=
      hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcmaxIoo)
    exact
      ⟨cmax, hcmaxIoo,
        deriv_eq_zero_of_relative_extremum hcmaxIoo hdiff_cmax (Or.inl hrelmax)⟩
  · have hmax_eq : f cmax = f a := le_antisymm (le_of_not_gt hmax_gt) hmax_ge
    by_cases hmin_lt : f cmin < f a
    · have hne_a : cmin ≠ a := by
        intro h
        have : f cmin = f a := by simp [h]
        linarith
      have hne_b : cmin ≠ b := by
        intro h
        have : f cmin = f b := by simp [h]
        have : f cmin = f a := by simpa [hend] using this
        linarith
      have hlt_a : a < cmin := lt_of_le_of_ne hcmin.1 hne_a.symm
      have hlt_b : cmin < b := lt_of_le_of_ne hcmin.2 hne_b
      have hcminIoo : cmin ∈ Set.Ioo a b := ⟨hlt_a, hlt_b⟩
      have hrelmin : RelativeMinOn (Set.Ioo a b) f cmin := by
        refine ⟨1, by norm_num, ?_⟩
        intro x hx _hxlt
        have hxIcc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.le⟩
        exact hmin_on x hxIcc
      have hdiff_cmin : DifferentiableAt ℝ f cmin :=
        hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcminIoo)
      exact
        ⟨cmin, hcminIoo,
          deriv_eq_zero_of_relative_extremum hcminIoo hdiff_cmin (Or.inr hrelmin)⟩
    · have hmin_eq : f cmin = f a :=
        le_antisymm hmin_le (le_of_not_gt hmin_lt)
      have hconst : ∀ x ∈ Set.Icc a b, f x = f a := by
        intro x hx
        have hx_ge : f a ≤ f x := by
          have hx_ge' : f cmin ≤ f x := hmin_on x hx
          simpa [hmin_eq] using hx_ge'
        have hx_le : f x ≤ f a := by
          have hx_le' : f x ≤ f cmax := hmax_on x hx
          simpa [hmax_eq] using hx_le'
        exact le_antisymm hx_le hx_ge
      have hconstIoo : ∀ x ∈ Set.Ioo a b, f x = f a := fun x hx =>
        hconst x ⟨hx.1.le, hx.2.le⟩
      have hcIoo_mid : (a + b) / 2 ∈ Set.Ioo a b := by
        constructor <;> linarith
      let c : ℝ := (a + b) / 2
      have hcIoo : c ∈ Set.Ioo a b := by
        simpa [c] using hcIoo_mid
      have hdiff_c : DifferentiableAt ℝ f c :=
        hdiff.differentiableAt (isOpen_Ioo.mem_nhds hcIoo)
      have hrelmax : RelativeMaxOn (Set.Ioo a b) f c := by
        refine ⟨1, by norm_num, ?_⟩
        intro x hx _hxlt
        have hxconst : f x = f a := hconstIoo x hx
        have hcconst : f c = f a := hconstIoo c hcIoo
        simp [hxconst, hcconst]
      exact
        ⟨c, hcIoo, deriv_eq_zero_of_relative_extremum hcIoo hdiff_c (Or.inl hrelmax)⟩

#print axioms recovered_5
alias «rolle» := recovered_5

theorem recovered_6
    {f : ℝ → ℝ} {a b : ℝ} (h₁ : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, f b - f a = deriv f c * (b - a) := by
  classical
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h₁.ne'
  let m : ℝ := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f x - f b - m * (x - b)
  have hmul : m * (b - a) = f b - f a := by
    change ((f b - f a) / (b - a)) * (b - a) = f b - f a
    field_simp [hne]
  have hga : g a = 0 := by
    calc
      g a = f a - f b - m * (a - b) := rfl
      _ = f a - f b + m * (b - a) := by ring
      _ = f a - f b + (f b - f a) := by simp [hmul]
      _ = 0 := by ring
  have hgb : g b = 0 := by
    simp [g]
  have hcont_const : ContinuousOn (fun _ => f b) (Set.Icc a b) :=
    continuous_const.continuousOn
  have hcont_linear : ContinuousOn (fun x => m * (x - b)) (Set.Icc a b) := by
    have hconst : Continuous fun _ : ℝ => m := continuous_const
    have hsub : Continuous fun x : ℝ => x - b :=
      continuous_id.sub continuous_const
    exact (hconst.mul hsub).continuousOn
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    (hcont.sub hcont_const).sub hcont_linear
  have hdiff_const : DifferentiableOn ℝ (fun _ : ℝ => f b) (Set.Ioo a b) :=
    differentiableOn_const (c := f b) (s := Set.Ioo a b)
  have hdiff_linear : DifferentiableOn ℝ (fun x => m * (x - b)) (Set.Ioo a b) := by
    have hsub : Differentiable ℝ fun x : ℝ => x - b :=
      differentiable_id.sub_const b
    exact (hsub.const_mul m).differentiableOn
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo a b) :=
    (hdiff.sub hdiff_const).sub hdiff_linear
  obtain ⟨c, hc, hderivg⟩ :=
    rolle h₁ hcont_g hdiff_g (by simp [hga, hgb])
  have hderiv_f : DifferentiableAt ℝ f c :=
    hdiff.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hderiv_const_at : HasDerivAt (fun _ : ℝ => f b) 0 c := by
    simpa using (hasDerivAt_const c (f b))
  have hderiv_sub : HasDerivAt (fun x : ℝ => x - b) 1 c := by
    simpa using (hasDerivAt_id c).sub_const b
  have hderiv_linear_at : HasDerivAt (fun x : ℝ => m * (x - b)) m c := by
    simpa using (hderiv_sub.const_mul m)
  have hderivg' : deriv g c = deriv f c - m := by
    have h :=
      ((hderiv_f.hasDerivAt.sub hderiv_const_at).sub hderiv_linear_at).deriv
    simpa [g] using h
  have hfm : deriv f c = m := by
    have hzero : deriv f c - m = 0 := by
      simpa [hderivg'] using hderivg
    exact sub_eq_zero.mp hzero
  refine ⟨c, hc, ?_⟩
  calc
    f b - f a = m * (b - a) := by simp [hmul]
    _ = deriv f c * (b - a) := by simp [hfm]

#print axioms recovered_6
alias «mean_value_theorem» := recovered_6

theorem recovered_7
    {f φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont_f : ContinuousOn f (Set.Icc a b))
    (hcont_φ : ContinuousOn φ (Set.Icc a b))
    (hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b))
    (hdiff_φ : DifferentiableOn ℝ φ (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b,
      (f b - f a) * deriv φ c = deriv f c * (φ b - φ a) := by
  classical
                                                  
  let g : ℝ → ℝ := fun x => (f b - f a) * φ x - (φ b - φ a) * f x
                                         
  have hga : g a = g b := by
    dsimp [g]
    ring
                                                    
  have hcont_g : ContinuousOn g (Set.Icc a b) := by
    have hcont1 :
        ContinuousOn (fun x => (f b - f a) * φ x) (Set.Icc a b) :=
      continuousOn_const.mul hcont_φ
    have hcont2 :
        ContinuousOn (fun x => (φ b - φ a) * f x) (Set.Icc a b) :=
      continuousOn_const.mul hcont_f
    simpa [g] using hcont1.sub hcont2
                                                      
  have hdiff_g : DifferentiableOn ℝ g (Set.Ioo a b) := by
    have hdiff1 :
        DifferentiableOn ℝ (fun x => (f b - f a) * φ x) (Set.Ioo a b) :=
      hdiff_φ.const_mul (f b - f a)
    have hdiff2 :
        DifferentiableOn ℝ (fun x => (φ b - φ a) * f x) (Set.Ioo a b) :=
      hdiff_f.const_mul (φ b - φ a)
    simpa [g] using hdiff1.sub hdiff2
  obtain ⟨c, hc, hderivg⟩ := rolle hab hcont_g hdiff_g hga
  have hderiv_f : DifferentiableAt ℝ f c :=
    hdiff_f.differentiableAt (isOpen_Ioo.mem_nhds hc)
  have hderiv_φ : DifferentiableAt ℝ φ c :=
    hdiff_φ.differentiableAt (isOpen_Ioo.mem_nhds hc)
                                  
  have hderivg' :
      deriv g c =
        (f b - f a) * deriv φ c - (φ b - φ a) * deriv f c := by
    have h1 :
        HasDerivAt (fun x => (f b - f a) * φ x)
          ((f b - f a) * deriv φ c) c := by
      simpa using (hderiv_φ.hasDerivAt.const_mul (f b - f a))
    have h2 :
        HasDerivAt (fun x => (φ b - φ a) * f x)
          ((φ b - φ a) * deriv f c) c := by
      simpa using (hderiv_f.hasDerivAt.const_mul (φ b - φ a))
    have h := (h1.sub h2).deriv
    simpa [g] using h
  have hzero :
      (f b - f a) * deriv φ c - (φ b - φ a) * deriv f c = 0 := by
    simpa [hderivg'] using hderivg
  have hmain :
      (f b - f a) * deriv φ c = (φ b - φ a) * deriv f c :=
    sub_eq_zero.mp hzero
  refine ⟨c, hc, ?_⟩
  simpa [mul_comm] using hmain

#print axioms recovered_7
alias «cauchy_mean_value_theorem» := recovered_7

lemma recovered_8 {I : Set ℝ} (hI : Set.OrdConnected I) {f : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ f I) (hderiv : ∀ x ∈ I, deriv f x = 0) :
    ∀ {x y}, x ∈ I → y ∈ I → f x = f y := by
  first
  | exact _root_.Set.OrdConnected.eq_of_deriv_eq_zero
  | exact _root_.Set.OrdConnected.eq_of_deriv_eq_zero (I := I) (hI := hI) (f := f) (hdiff := hdiff) (hderiv := hderiv)
  | solve | apply _root_.Set.OrdConnected.eq_of_deriv_eq_zero <;> assumption
  | solve | symm; apply _root_.Set.OrdConnected.eq_of_deriv_eq_zero <;> assumption

#print axioms recovered_8
alias «deriv_zero_on_interval_const» := recovered_8

lemma recovered_9 {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (MonotoneOn f I ↔ ∀ x ∈ I, 0 ≤ deriv f x) := by
  first
  | exact _root_.Set.OrdConnected.monotoneOn_iff_deriv_nonneg
  | exact _root_.Set.OrdConnected.monotoneOn_iff_deriv_nonneg (I := I) (hI := hI) (hInt := hInt) (f := f) (hdiff := hdiff)
  | solve | apply _root_.Set.OrdConnected.monotoneOn_iff_deriv_nonneg <;> assumption
  | solve | symm; apply _root_.Set.OrdConnected.monotoneOn_iff_deriv_nonneg <;> assumption

#print axioms recovered_9
alias «increasingOn_iff_deriv_nonneg» := recovered_9

lemma recovered_10 {I : Set ℝ} (hI : Set.OrdConnected I)
    (hInt : (interior I).Nonempty) {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I) :
    (AntitoneOn f I ↔ ∀ x ∈ I, deriv f x ≤ 0) := by
  first
  | exact _root_.Set.OrdConnected.antitoneOn_iff_deriv_nonpos
  | exact _root_.Set.OrdConnected.antitoneOn_iff_deriv_nonpos (I := I) (hI := hI) (hInt := hInt) (f := f) (hdiff := hdiff)
  | solve | apply _root_.Set.OrdConnected.antitoneOn_iff_deriv_nonpos <;> assumption
  | solve | symm; apply _root_.Set.OrdConnected.antitoneOn_iff_deriv_nonpos <;> assumption

#print axioms recovered_10
alias «decreasingOn_iff_deriv_nonpos» := recovered_10

lemma recovered_11 {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hpos : ∀ x ∈ I, 0 < deriv f x) :
    StrictMonoOn f I := by
  have hpos_int : ∀ x ∈ interior I, 0 < deriv f x := fun x hx =>
    hpos x (interior_subset hx)
  have hcont : ContinuousOn f I := hdiff.continuousOn
  exact strictMonoOn_of_deriv_pos hI.convex hcont hpos_int

#print axioms recovered_11
alias «strictMonoOn_of_deriv_pos'» := recovered_11

lemma recovered_12 {I : Set ℝ} (hI : Set.OrdConnected I)
    {f : ℝ → ℝ} (hdiff : DifferentiableOn ℝ f I)
    (hneg : ∀ x ∈ I, deriv f x < 0) :
    StrictAntiOn f I := by
  have hneg_int : ∀ x ∈ interior I, deriv f x < 0 := fun x hx =>
    hneg x (interior_subset hx)
  have hcont : ContinuousOn f I := hdiff.continuousOn
  exact strictAntiOn_of_deriv_neg hI.convex hcont hneg_int

#print axioms recovered_12
alias «strictAntiOn_of_deriv_neg'» := recovered_12

lemma recovered_13 {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, deriv f z ≤ 0) :
    f y ≤ f x := by
  have hsub : f y - f x ≤ 0 := by
    obtain ⟨c, hc, hsec⟩ := mean_value_theorem hxy hcont hdiff
    have hmul : deriv f c * (y - x) ≤ 0 := by
      have hdc : deriv f c ≤ 0 := hderiv c hc
      have hpos : 0 ≤ y - x := sub_nonneg.mpr hxy.le
      exact mul_nonpos_of_nonpos_of_nonneg hdc hpos
    simpa [hsec] using hmul
  exact sub_nonpos.mp hsub

#print axioms recovered_13
alias «mvt_le_of_deriv_nonpos» := recovered_13

lemma recovered_14 {f : ℝ → ℝ} {x y : ℝ} (hxy : x < y)
    (hcont : ContinuousOn f (Set.Icc x y))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo x y))
    (hderiv : ∀ z ∈ Set.Ioo x y, 0 ≤ deriv f z) :
    f x ≤ f y := by
  have hsub : 0 ≤ f y - f x := by
    obtain ⟨c, hc, hsec⟩ := mean_value_theorem hxy hcont hdiff
    have hmul : 0 ≤ deriv f c * (y - x) := by
      have hdc : 0 ≤ deriv f c := hderiv c hc
      have hpos : 0 ≤ y - x := sub_nonneg.mpr hxy.le
      exact mul_nonneg hdc hpos
    simpa [hsec] using hmul
  exact sub_nonneg.mp hsub

#print axioms recovered_14
alias «mvt_ge_of_deriv_nonneg» := recovered_14

theorem recovered_15
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hle : ∀ x ∈ Set.Ioo a c, deriv f x ≤ 0)
    (hge : ∀ x ∈ Set.Ioo c b, 0 ≤ deriv f x) :
    IsMinOn f (Set.Ioo a b) c := by
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  ·                
    have hsubset : Set.Icc x c ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩
    have hcont' : ContinuousOn f (Set.Icc x c) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo x c ⊆ Set.Ioo a c := by
      intro z hz
      exact ⟨lt_trans hx.1 hz.1, hz.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo x c) :=
      hdiff₁.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo x c, deriv f z ≤ 0 := by
      intro z hz
      exact hle z ⟨lt_trans hx.1 hz.1, hz.2⟩
    exact mvt_le_of_deriv_nonpos hxc hcont' hdiff' hderiv'
  ·                
    simp
  ·                
    have hsubset : Set.Icc c x ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hcont' : ContinuousOn f (Set.Icc c x) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo c x ⊆ Set.Ioo c b := by
      intro z hz
      exact ⟨hz.1, lt_trans hz.2 hx.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo c x) :=
      hdiff₂.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo c x, 0 ≤ deriv f z := by
      intro z hz
      exact hge z ⟨hz.1, lt_trans hz.2 hx.2⟩
    exact mvt_ge_of_deriv_nonneg hcx hcont' hdiff' hderiv'

#print axioms recovered_15
alias «absMinOf_deriv_nonpos_left_nonneg_right» := recovered_15

theorem recovered_16
    {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hdiff₁ : DifferentiableOn ℝ f (Set.Ioo a c))
    (hdiff₂ : DifferentiableOn ℝ f (Set.Ioo c b))
    (hge : ∀ x ∈ Set.Ioo a c, 0 ≤ deriv f x)
    (hle : ∀ x ∈ Set.Ioo c b, deriv f x ≤ 0) :
    IsMaxOn f (Set.Ioo a b) c := by
  intro x hx
  rcases lt_trichotomy x c with hxc | rfl | hcx
  ·                
    have hsubset : Set.Icc x c ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hc.2⟩
    have hcont' : ContinuousOn f (Set.Icc x c) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo x c ⊆ Set.Ioo a c := by
      intro z hz
      exact ⟨lt_trans hx.1 hz.1, hz.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo x c) :=
      hdiff₁.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo x c, 0 ≤ deriv f z := by
      intro z hz
      exact hge z ⟨lt_trans hx.1 hz.1, hz.2⟩
    exact mvt_ge_of_deriv_nonneg hxc hcont' hdiff' hderiv'
  ·                
    simp
  ·                
    have hsubset : Set.Icc c x ⊆ Set.Ioo a b := by
      intro t ht
      exact ⟨lt_of_lt_of_le hc.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
    have hcont' : ContinuousOn f (Set.Icc c x) := hcont.mono hsubset
    have hsubset_diff : Set.Ioo c x ⊆ Set.Ioo c b := by
      intro z hz
      exact ⟨hz.1, lt_trans hz.2 hx.2⟩
    have hdiff' : DifferentiableOn ℝ f (Set.Ioo c x) :=
      hdiff₂.mono hsubset_diff
    have hderiv' : ∀ z ∈ Set.Ioo c x, deriv f z ≤ 0 := by
      intro z hz
      exact hle z ⟨hz.1, lt_trans hz.2 hx.2⟩
    exact mvt_le_of_deriv_nonpos hcx hcont' hdiff' hderiv'

#print axioms recovered_16
alias «absMaxOf_deriv_nonneg_left_nonpos_right» := recovered_16

theorem recovered_17 {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[>] a) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) a ∧
      derivWithin f (Set.Icc a b) a = L := by
  first
  | exact _root_.deriv_at_left_endpoint_of_tendsto
  | exact _root_.deriv_at_left_endpoint_of_tendsto (f := f) (a := a) (b := b) (L := L) (hab := hab) (hcont := hcont) (hdiff := hdiff) (hlim := hlim)
  | solve | apply _root_.deriv_at_left_endpoint_of_tendsto <;> assumption
  | solve | symm; apply _root_.deriv_at_left_endpoint_of_tendsto <;> assumption

#print axioms recovered_17
alias «deriv_at_left_endpoint_of_tendsto» := recovered_17

theorem recovered_18 {f : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hlim : Tendsto (fun x => deriv f x) (𝓝[<] b) (𝓝 L)) :
    DifferentiableWithinAt ℝ f (Set.Icc a b) b ∧
      derivWithin f (Set.Icc a b) b = L := by
  first
  | exact _root_.deriv_at_right_endpoint_of_tendsto
  | exact _root_.deriv_at_right_endpoint_of_tendsto (f := f) (a := a) (b := b) (L := L) (hab := hab) (hcont := hcont) (hdiff := hdiff) (hlim := hlim)
  | solve | apply _root_.deriv_at_right_endpoint_of_tendsto <;> assumption
  | solve | symm; apply _root_.deriv_at_right_endpoint_of_tendsto <;> assumption

#print axioms recovered_18
alias «deriv_at_right_endpoint_of_tendsto» := recovered_18

lemma recovered_19 {f : ℝ → ℝ} {a b : ℝ}
    (hfa : DifferentiableAt ℝ f a) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) a = deriv f a := by
  have h := hfa.hasDerivAt
  have hwithin : HasDerivWithinAt f (deriv f a) (Set.Icc a b) a := by
    simpa [h.deriv] using h.hasDerivWithinAt (s := Set.Icc a b)
  have hUD :
      UniqueDiffWithinAt ℝ (Set.Icc a b) a :=
    (uniqueDiffOn_Icc h₁) _ ⟨le_rfl, h₁.le⟩
  exact hwithin.derivWithin hUD

#print axioms recovered_19
alias «derivWithin_left_eq_deriv» := recovered_19

lemma recovered_20 {f : ℝ → ℝ} {a b : ℝ}
    (hfb : DifferentiableAt ℝ f b) (h₁ : a < b) :
    derivWithin f (Set.Icc a b) b = deriv f b := by
  have h := hfb.hasDerivAt
  have hwithin : HasDerivWithinAt f (deriv f b) (Set.Icc a b) b := by
    simpa [h.deriv] using h.hasDerivWithinAt (s := Set.Icc a b)
  have hUD :
      UniqueDiffWithinAt ℝ (Set.Icc a b) b :=
    (uniqueDiffOn_Icc h₁) _ ⟨h₁.le, le_rfl⟩
  exact hwithin.derivWithin hUD

#print axioms recovered_20
alias «derivWithin_right_eq_deriv» := recovered_20

theorem recovered_21
    {f : ℝ → ℝ} {a b y : ℝ} (h₁ : a < b)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (ha : DifferentiableAt ℝ f a) (hb : DifferentiableAt ℝ f b)
    (hy : (deriv f a < y ∧ y < deriv f b) ∨ (deriv f a > y ∧ y > deriv f b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = y := by
  first
  | exact _root_.darboux_deriv
  | exact _root_.darboux_deriv (f := f) (a := a) (b := b) (y := y) (h₁ := h₁) (hdiff := hdiff) (ha := ha) (hb := hb) (hy := hy)
  | solve | apply _root_.darboux_deriv <;> assumption
  | solve | symm; apply _root_.darboux_deriv <;> assumption

#print axioms recovered_21
alias «darboux_deriv» := recovered_21

noncomputable def recovered_22 (x : ℝ) : ℝ :=
  (x * Real.sin x⁻¹) ^ 2


example : @recovered_22 = (by first | exact @_root_.Real.oscillatorySquared | (apply _root_.Real.oscillatorySquared <;> assumption) | (intros; apply _root_.Real.oscillatorySquared <;> assumption)) := rfl
#print axioms recovered_22
noncomputable abbrev oscillatorySquared (x : ℝ) : ℝ :=
  (x * Real.sin x⁻¹) ^ 2


lemma recovered_23 (x : ℝ) :
    |oscillatorySquared x| ≤ x ^ 2 := by
  classical
  have hbound :
      |x * Real.sin x⁻¹| ≤ |x| := by
    have := Real.abs_sin_le_one x⁻¹
    simpa [abs_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left this (abs_nonneg x)
  have hxle :
      (x * Real.sin x⁻¹) ^ 2 ≤ x ^ 2 := by
    simpa [pow_two, sq_abs] using (sq_le_sq.mpr hbound)
  have hnonneg :
      0 ≤ (x * Real.sin x⁻¹) ^ 2 := sq_nonneg _
  simpa [oscillatorySquared, abs_of_nonneg hnonneg] using hxle

#print axioms recovered_23
alias «oscillatorySquared_abs_le_square» := recovered_23

lemma recovered_24 :
    HasDerivAt oscillatorySquared 0 0 := by
  classical
  have hsmall :
      (fun x : ℝ => oscillatorySquared x) =o[𝓝 0] fun x => x := by
    refine (Asymptotics.isLittleO_iff.2 ?_)
    intro ε hε
    have hball :
        {x : ℝ | |x| < ε} ∈ 𝓝 (0 : ℝ) := by
      simpa [Metric.ball, Real.dist_eq, sub_eq_add_neg] using
        Metric.ball_mem_nhds (0 : ℝ) hε
    refine Filter.mem_of_superset hball ?_
    intro x hxlt
    have hxabs : |x| < ε := hxlt
    have hxle : |x| ≤ ε := le_of_lt hxabs
    have hxnonneg : 0 ≤ |x| := abs_nonneg _
    have hx_sq :
        |x| ^ 2 ≤ ε * |x| := by
      have hxmul :=
        mul_le_mul_of_nonneg_left hxle hxnonneg
      simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hxmul
    have hosc :
        |oscillatorySquared x| ≤ |x| ^ 2 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      simpa [hsq] using oscillatorySquared_abs_le_square x
    exact le_trans hosc hx_sq
  refine
    (hasDerivAt_iff_isLittleO (f := oscillatorySquared) (f' := 0) (x := 0)).2 ?_
  simpa [oscillatorySquared, sub_eq_add_neg] using hsmall

#print axioms recovered_24
alias «hasDerivAt_oscillatorySquared_zero» := recovered_24

lemma recovered_25 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt oscillatorySquared
      (2 * Real.sin x⁻¹ *
        (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x := by
  classical
  have h_inv :
      HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := by
    simpa using hasDerivAt_inv (x := x) hx
  have h_sin :
      HasDerivAt (fun y : ℝ => Real.sin y⁻¹)
        (-Real.cos x⁻¹ / x ^ 2) x := by
    have := (Real.hasDerivAt_sin x⁻¹).comp x h_inv
    simpa [Function.comp, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm,
      mul_assoc] using this
  have h_mul :
      HasDerivAt (fun y : ℝ => y * Real.sin y⁻¹)
        (Real.sin x⁻¹ - Real.cos x⁻¹ / x) x := by
    have h_id := hasDerivAt_id x
    have hx' : x ≠ 0 := hx
    have := h_id.mul h_sin
    simpa [Function.comp, div_eq_mul_inv, pow_two, mul_comm, mul_left_comm,
      mul_assoc, sub_eq_add_neg, hx'] using this
  have h_pow :
      HasDerivAt (fun y : ℝ => (y * Real.sin y⁻¹) ^ 2)
        (2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x)) x := by
    simpa using (h_mul.pow 2)
  have hmain :
      2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x) =
        2 * Real.sin x⁻¹ *
          (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
    have hx' : x ≠ 0 := hx
    have hfirst :
        2 * (x * Real.sin x⁻¹) * Real.sin x⁻¹ =
          2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹) := by
      simp [mul_comm, mul_left_comm]
    have hsecond :
        2 * (x * Real.sin x⁻¹) * (Real.cos x⁻¹ / x) =
          2 * Real.sin x⁻¹ * Real.cos x⁻¹ := by
      simp [div_eq_mul_inv, hx', mul_comm, mul_left_comm, mul_assoc]
    calc
      2 * (x * Real.sin x⁻¹) *
          (Real.sin x⁻¹ - Real.cos x⁻¹ / x)
          = 2 * (x * Real.sin x⁻¹) * Real.sin x⁻¹ -
              2 * (x * Real.sin x⁻¹) * (Real.cos x⁻¹ / x) := by
                simp [mul_sub]
      _ = 2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹) -
            2 * Real.sin x⁻¹ * Real.cos x⁻¹ := by
          simp [hfirst, hsecond]
      _ = 2 * Real.sin x⁻¹ *
            (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
          simp [mul_sub, mul_comm, mul_left_comm]
  have hfinal :
      HasDerivAt (fun y : ℝ => (y * Real.sin y⁻¹) ^ 2)
        (2 * Real.sin x⁻¹ *
          (x * Real.sin x⁻¹ - Real.cos x⁻¹)) x :=
    by simpa [hmain] using h_pow
  simpa [oscillatorySquared] using hfinal

#print axioms recovered_25
alias «hasDerivAt_oscillatorySquared_of_ne_zero» := recovered_25

lemma recovered_26 : Differentiable ℝ oscillatorySquared := by
  classical
  intro x
  by_cases hx : x = 0
  · simpa [hx] using
      hasDerivAt_oscillatorySquared_zero.differentiableAt
  · exact
      (hasDerivAt_oscillatorySquared_of_ne_zero hx).differentiableAt

#print axioms recovered_26
alias «differentiable_oscillatorySquared» := recovered_26

lemma recovered_27 {x : ℝ} (hx : x ≠ 0) :
    deriv oscillatorySquared x =
      2 * Real.sin x⁻¹ * (x * Real.sin x⁻¹ - Real.cos x⁻¹) := by
  classical
  simpa using
    (hasDerivAt_oscillatorySquared_of_ne_zero hx).deriv

#print axioms recovered_27
alias «deriv_oscillatorySquared_of_ne_zero» := recovered_27

lemma recovered_28 : deriv oscillatorySquared 0 = 0 := by
  simpa using
    hasDerivAt_oscillatorySquared_zero.deriv

#print axioms recovered_28
alias «deriv_oscillatorySquared_at_zero» := recovered_28

lemma recovered_29 : IsMinOn oscillatorySquared Set.univ 0 := by
  intro x _
  have hnonneg :
      0 ≤ oscillatorySquared x := by
    simpa [oscillatorySquared] using
      (sq_nonneg (x * Real.sin x⁻¹))
  simpa [oscillatorySquared] using hnonneg

#print axioms recovered_29
alias «oscillatorySquared_isGlobalMin» := recovered_29

noncomputable def recovered_30 (n : ℕ) : ℝ :=
  1 / (Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


example : @recovered_30 = (by first | exact @_root_.Real.oscSeq₁ | (apply _root_.Real.oscSeq₁ <;> assumption) | (intros; apply _root_.Real.oscSeq₁ <;> assumption)) := rfl
#print axioms recovered_30
noncomputable abbrev oscSeq₁ (n : ℕ) : ℝ :=
  1 / (Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


noncomputable def recovered_31 (n : ℕ) : ℝ :=
  1 / (3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


example : @recovered_31 = (by first | exact @_root_.Real.oscSeq₂ | (apply _root_.Real.oscSeq₂ <;> assumption) | (intros; apply _root_.Real.oscSeq₂ <;> assumption)) := rfl
#print axioms recovered_31
noncomputable abbrev oscSeq₂ (n : ℕ) : ℝ :=
  1 / (3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi))


lemma recovered_32 (n : ℕ) : 0 < oscSeq₁ n := by
  have hden :
      0 < Real.pi / 4 + (n : ℝ) * (2 * Real.pi) := by
    have hx :
        0 ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    exact add_pos_of_pos_of_nonneg (by positivity) hx
  simpa [oscSeq₁] using one_div_pos.mpr hden

#print axioms recovered_32
alias «oscSeq₁_pos» := recovered_32

lemma recovered_33 (n : ℕ) : 0 < oscSeq₂ n := by
  have hden :
      0 < 3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi) := by
    have hx :
        0 ≤ (n : ℝ) * (2 * Real.pi) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    exact add_pos_of_pos_of_nonneg (by positivity) hx
  simpa [oscSeq₂] using one_div_pos.mpr hden

#print axioms recovered_33
alias «oscSeq₂_pos» := recovered_33

lemma recovered_34 {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) * a + b) atTop atTop := by
  refine Filter.tendsto_atTop.mpr ?_
  intro A
  obtain ⟨N, hN⟩ := exists_nat_ge ((A - b) / a)
  have ha_ne : a ≠ 0 := ne_of_gt ha
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  have hN' : (A - b) / a ≤ (n : ℝ) :=
    le_trans hN (by exact_mod_cast hn)
  have hmul :
      A - b ≤ (n : ℝ) * a := by
    have := mul_le_mul_of_nonneg_right hN' (le_of_lt ha)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc,
      sub_eq_add_neg, ha_ne] using this
  have hfinal : A ≤ (n : ℝ) * a + b := by
    have := add_le_add_right hmul b
    simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
  exact hfinal

#print axioms recovered_34
alias «tendsto_nat_mul_add_const_atTop» := recovered_34

lemma recovered_35 :
    Tendsto oscSeq₁ atTop (𝓝 (0 : ℝ)) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi / 4)
        atTop atTop :=
    tendsto_nat_mul_add_const_atTop (by positivity : 0 < 2 * Real.pi)
  have hInv :
      Tendsto (fun n : ℕ => ((n : ℝ) * (2 * Real.pi) + Real.pi / 4)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hfun :
      (fun n : ℕ =>
        ((n : ℝ) * (2 * Real.pi) + Real.pi / 4)⁻¹) = oscSeq₁ := by
    funext n
    simp [oscSeq₁, add_comm, one_div]
  simpa [hfun] using hInv

#print axioms recovered_35
alias «oscSeq₁_tendsto_zero» := recovered_35

lemma recovered_36 :
    Tendsto oscSeq₂ atTop (𝓝 (0 : ℝ)) := by
  have hden :
      Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)
        atTop atTop :=
    tendsto_nat_mul_add_const_atTop (by positivity : 0 < 2 * Real.pi)
  have hInv :
      Tendsto (fun n : ℕ => ((n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)⁻¹)
        atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hden
  have hfun :
      (fun n : ℕ =>
        ((n : ℝ) * (2 * Real.pi) + 3 * Real.pi / 4)⁻¹) = oscSeq₂ := by
    funext n
    simp [oscSeq₂, add_comm, one_div]
  simpa [hfun] using hInv

#print axioms recovered_36
alias «oscSeq₂_tendsto_zero» := recovered_36

lemma recovered_37 (n : ℕ) :
    Real.sin (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  have :=
    Real.sin_add_int_mul_two_pi (Real.pi / 4) (n : ℤ)
  simpa [oscSeq₁, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div,
    Real.sin_pi_div_four] using this

#print axioms recovered_37
alias «sin_inv_oscSeq₁» := recovered_37

lemma recovered_38 (n : ℕ) :
    Real.cos (oscSeq₁ n)⁻¹ = Real.sqrt 2 / 2 := by
  have :=
    Real.cos_add_int_mul_two_pi (Real.pi / 4) (n : ℤ)
  simpa [oscSeq₁, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div,
    Real.cos_pi_div_four] using this

#print axioms recovered_38
alias «cos_inv_oscSeq₁» := recovered_38

lemma recovered_39 (n : ℕ) :
    Real.sin (oscSeq₂ n)⁻¹ = Real.sqrt 2 / 2 := by
  have hsin_base :
      Real.sin (oscSeq₂ n)⁻¹ = Real.sin (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.sin_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hval :
      Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    calc
      Real.sin (3 * Real.pi / 4)
          = Real.sin (Real.pi / 4) := by
              simp [this, Real.sin_pi_sub]
      _ = Real.sqrt 2 / 2 := by
        simp [Real.sin_pi_div_four]
  exact hsin_base.trans hval

#print axioms recovered_39
alias «sin_inv_oscSeq₂» := recovered_39

lemma recovered_40 (n : ℕ) :
    Real.cos (oscSeq₂ n)⁻¹ = -Real.sin (oscSeq₂ n)⁻¹ := by
  have hcos_base :
      Real.cos (oscSeq₂ n)⁻¹ = Real.cos (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.cos_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hsin_base :
      Real.sin (oscSeq₂ n)⁻¹ = Real.sin (3 * Real.pi / 4) := by
    simpa [oscSeq₂, Int.cast_ofNat, mul_comm, mul_left_comm, mul_assoc, one_div]
      using Real.sin_add_int_mul_two_pi (3 * Real.pi / 4) (n : ℤ)
  have hval :
      Real.cos (3 * Real.pi / 4) = -Real.sin (3 * Real.pi / 4) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    calc
      Real.cos (3 * Real.pi / 4)
          = -Real.cos (Real.pi / 4) := by
              simp [this, Real.cos_pi_sub]
      _ = -Real.sin (Real.pi / 4) := by
        simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
      _ = -Real.sin (3 * Real.pi / 4) := by
        simp [this, Real.sin_pi_sub]
  have hsin_neg :
      -Real.sin (3 * Real.pi / 4) = -Real.sin (oscSeq₂ n)⁻¹ :=
    congrArg (fun t => -t) hsin_base.symm
  exact hcos_base.trans (hval.trans hsin_neg)

#print axioms recovered_40
alias «cos_inv_oscSeq₂» := recovered_40

lemma recovered_41 (n : ℕ) :
    deriv oscillatorySquared (oscSeq₁ n) = oscSeq₁ n - 1 := by
  exact _root_.Real.deriv_oscillatorySquared_oscSeq₁ n

#print axioms recovered_41
alias «deriv_oscillatorySquared_oscSeq₁» := recovered_41

lemma recovered_42 (n : ℕ) :
    deriv oscillatorySquared (oscSeq₂ n) = oscSeq₂ n + 1 := by
  exact _root_.Real.deriv_oscillatorySquared_oscSeq₂ n

#print axioms recovered_42
alias «deriv_oscillatorySquared_oscSeq₂» := recovered_42

lemma recovered_43 :
    ¬ ContinuousAt (fun x => deriv oscillatorySquared x) 0 := by
  exact _root_.Real.deriv_oscillatorySquared_not_continuous_at_zero

#print axioms recovered_43
alias «deriv_oscillatorySquared_not_continuous_at_zero» := recovered_43

lemma recovered_44 :
    ∀ ε > 0, ∃ x₁ x₂,
      x₁ ∈ Set.Ioo (-ε) ε ∧ x₂ ∈ Set.Ioo (-ε) ε ∧
      deriv oscillatorySquared x₁ < 0 ∧ deriv oscillatorySquared x₂ > 0 := by
  exact _root_.Real.deriv_oscillatorySquared_sign_changes

#print axioms recovered_44
alias «deriv_oscillatorySquared_sign_changes» := recovered_44
end Section02
end Chap04

lemma recovered_45 (n : ℕ) : oscSeq₁ n ≠ 0 := ne_of_gt (oscSeq₁_pos n)

#print axioms recovered_45
alias «oscSeq₁_ne_zero» := recovered_45

lemma recovered_46 (n : ℕ) : oscSeq₂ n ≠ 0 := ne_of_gt (oscSeq₂_pos n)

#print axioms recovered_46
alias «oscSeq₂_ne_zero» := recovered_46



end Recovery_F_cd2b1c77a92020193d44a667
