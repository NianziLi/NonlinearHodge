import NonlinearBKNMorphism.Cohomology.Sections.LinePrimitive
import NonlinearBKNMorphism.Geometry.Subfibrations.LeviForm
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The curvature of the Chern connection in a holomorphic frame

For h > 0 the connection form is ∂ log h. In real smooth parameters
its exterior derivative has imaginary part ddᶜ log h / 2. The computation
uses a complex chart on the base, while the parameter maps may be real.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner.Line

open Complex Filter Topology Set Coupling.Global Subfibrations
open scoped Manifold ContDiff ComplexConjugate

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "R" => 𝓘(ℝ,B)
local notation "C" => 𝓘(ℂ,B)

def holPart : (B →L[ℝ] ℝ) →L[ℝ] (B →L[ℝ] ℂ) :=
  let T := (ContinuousLinearMap.compL ℝ B ℝ ℂ) ofRealCLM
  let J := ((ContinuousLinearMap.compL ℝ B B ℂ).flip rotation)
  (2 : ℂ)⁻¹ • (T - I • J.comp T)

theorem holPart_apply (L : B →L[ℝ] ℝ) (v : B) :
    holPart L v = (L v - I * L (I • v)) / 2 := by
  rw [div_eq_inv_mul]
  rfl

theorem holPart_im (L : B →L[ℝ] ℝ) (v : B) :
    (holPart L v).im = -L (I • v) / 2 := by
  rw [holPart_apply,← ofReal_ofNat]
  simp [-ofReal_ofNat]

def pulled (k : B → ℝ) (g : E → B) (y : E) : E →L[ℝ] ℂ :=
  (holPart (fderiv ℝ k (g y))).comp (fderiv ℝ g y)

variable {k : B → ℝ} {g : E → B} {x : E}

theorem pulled_smooth (hk : ContDiffAt ℝ ∞ k (g x)) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (pulled k g) x :=
  (holPart.contDiff.contDiffAt.comp x ((hk.fderiv_right (by simp)).comp x hg)).clm_comp
    (hg.fderiv_right (by simp))

theorem pulled_deriv (hk : ContDiffAt ℝ ∞ k (g x)) (hg : ContDiffAt ℝ ∞ g x) (v w : E) :
    fderiv ℝ (pulled k g) x v w =
      holPart (fderiv ℝ (fderiv ℝ k) (g x) (fderiv ℝ g x v)) (fderiv ℝ g x w) +
      holPart (fderiv ℝ k (g x)) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have ha := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hb := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd := (holPart.hasFDerivAt.comp x (ha.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt)).clm_comp hb
  rw [add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun hd.fderiv v) w

theorem pulled_curvature (hk : ContDiffAt ℝ ∞ k (g x)) (hg : ContDiffAt ℝ ∞ g x) (v w : E) :
    (fderiv ℝ (pulled k g) x v w - fderiv ℝ (pulled k g) x w v).im =
      levi k (g x) ![fderiv ℝ g x v,fderiv ℝ g x w] / 2 := by
  rw [pulled_deriv hk hg,pulled_deriv hk hg,
    hg.isSymmSndFDerivAt (by simp) v w,add_sub_add_right_eq_sub,sub_im,
    holPart_im,holPart_im,levi_apply hk]
  ring

variable [FiniteDimensional ℂ B] [IsManifold 𝓘(ℂ,B) 1 S]
local instance chartComplex : IsManifold C ∞ S := complexAtlasSmooth B S
local instance chartReal : IsManifold R ∞ S := Graphs.realBaseSmooth B S

namespace Atlas
variable (L : Atlas B S) {i s : S}

def logWeight (i : S) := Real.log ∘ L.h i
def weightChart (i s : S) := L.logWeight i ∘ (chartAt B s).symm

theorem chart_h (s : S) {y : B} (hy : y ∈ (chartAt B s).target)
    (hi : (chartAt B s).symm y ∈ L.U i) :
    ContDiffAt ℝ ∞ (L.h i ∘ (chartAt B s).symm) y :=
  ((L.smooth i _ hi).comp y ((contMDiffOn_chart_symm (I := R) (n := ∞) (x := s)).contMDiffAt
    ((chartAt B s).open_target.mem_nhds hy))).contDiffAt

theorem chart_log (s : S) {y : B} (hy : y ∈ (chartAt B s).target)
    (hi : (chartAt B s).symm y ∈ L.U i) :
    ContDiffAt ℝ ∞ (L.weightChart i s) y :=
  (L.chart_h s hy hi).log (L.pos i _ hi).ne'

theorem chart_form (s : S) {y : B} (hy : y ∈ (chartAt B s).target)
    (hi : (chartAt B s).symm y ∈ L.U i) (v : B) :
    L.pull i (chartAt B s).symm y v = holPart (fderiv ℝ (L.weightChart i s) y) v := by
  let c := chartAt B s
  have hr := (contMDiffOn_chart_symm (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_target.mem_nhds hy)
  have hc := (contMDiffOn_chart_symm (I := C) (n := ∞) (x := s)).contMDiffAt
    (c.open_target.mem_nhds hy)
  have hj : D B B c.symm y (I • v) = I • D B B c.symm y v :=
    complexJ_mfderiv (hc.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)) _
  have hh (w : B) : fderiv ℝ (L.weightChart i s) y w =
      D B ℝ (L.h i) (c.symm y) (D B B c.symm y w) / L.h i (c.symm y) := by
    change fderiv ℝ (Real.log ∘ (L.h i ∘ c.symm)) y w = _
    rw [fderiv_comp y (Real.differentiableAt_log (L.pos i _ hi).ne')
      ((L.chart_h s hy hi).differentiableAt (by simp)),Function.comp_apply,(Real.hasDerivAt_log
      (L.pos i _ hi).ne').hasFDerivAt.fderiv]
    change fderiv ℝ (L.h i ∘ c.symm) y w * (L.h i (c.symm y))⁻¹ = _
    rw [d_comp (L.smooth i _ hi) hr,div_eq_mul_inv]
  change L.A i (c.symm y) (D B B c.symm y v) = _
  rw [A_apply,holPart_apply,hh,hh,hj,ofReal_div,ofReal_div]
  ring

theorem chart_inverse (s : S) (q : S) (hq : q ∈ (chartAt B s).source) (v : B) :
    D B B (chartAt B s).symm (chartAt B s q) (D B B (chartAt B s) q v) = v := by
  let c := chartAt B s
  have he : c.symm ∘ c =ᶠ[𝓝 q] id := by
    filter_upwards [c.open_source.mem_nhds hq] with t ht using c.left_inv ht
  have hr := (contMDiffOn_chart_symm (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source hq))
  have hc := (contMDiffOn_chart (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_source.mem_nhds hq)
  have hh := mfderiv_comp q (hr.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hh
  exact DFunLike.congr_fun hh.symm v

theorem chart_center (s : S) (v : B) : D B B (chartAt B s) s v = v := by
  let c := chartAt B s
  have h : s ∈ c.source := mem_chart_source _ _
  have he : c ∘ c.symm =ᶠ[𝓝 (c s)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source h)] with t ht using c.right_inv ht
  have hc := (contMDiffOn_chart (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_source.mem_nhds h)
  have hh := deriv_inChart (hc.mdifferentiableAt (by simp))
  rw [he.fderiv_eq,fderiv_id] at hh
  exact DFunLike.congr_fun hh.symm v

variable {p : E → S} {U : Set E}

theorem pull_local (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,E) R ∞ p U)
    (hx : x ∈ U) (hi : p x ∈ L.U i) :
    L.pull i p =ᶠ[𝓝 x]
      pulled (L.weightChart i (p x)) ((chartAt B (p x)) ∘ p) := by
  let s := p x
  let c := chartAt B s
  have h : p x ∈ c.source := mem_chart_source _ _
  have ht := hp.continuousOn.continuousAt (ho.mem_nhds hx)
  filter_upwards [ho.mem_nhds hx,ht.eventually (c.open_source.eventually_mem h),
    ht.eventually ((L.opened i).eventually_mem hi)] with y hy hcy hiy
  have hj : c.symm (c (p y)) ∈ L.U i := by rw [c.left_inv hcy]; exact hiy
  have hc := (contMDiffOn_chart (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_source.mem_nhds hcy)
  ext v
  change L.A i (p y) (D E B p y v) =
    holPart (fderiv ℝ (L.weightChart i s) (c (p y))) (fderiv ℝ (c ∘ p) y v)
  rw [← L.chart_form s (c.map_source hcy) hj,d_comp hc (hp.contMDiffAt (ho.mem_nhds hy))]
  change _ = L.A i (c.symm (c (p y))) (D B B c.symm (c (p y)) (D B B c (p y) _))
  rw [chart_inverse s _ hcy,c.left_inv hcy]

theorem pull_levi (ho : IsOpen U) (hp : ContMDiffOn 𝓘(ℝ,E) R ∞ p U)
    (hx : x ∈ U) (hi : p x ∈ L.U i) :
    ContDiffAt ℝ ∞ (L.pull i p) x ∧ ∀ v w,
      (fderiv ℝ (L.pull i p) x v w - fderiv ℝ (L.pull i p) x w v).im =
        levi (L.weightChart i (p x)) (chartAt B (p x) (p x))
          ![D E B p x v, D E B p x w] / 2 := by
  let s := p x
  let c := chartAt B s
  have hs : p x ∈ c.source := mem_chart_source _ _
  have hh : c.symm (c (p x)) ∈ L.U i := by rw [c.left_inv hs]; exact hi
  have hc := (contMDiffOn_chart (I := R) (n := ∞) (x := s)).contMDiffAt
    (c.open_source.mem_nhds hs)
  have hk := L.chart_log s (c.map_source hs) hh
  have hg := (hc.comp x (hp.contMDiffAt (ho.mem_nhds hx))).contDiffAt
  have he := L.pull_local ho hp hx hi
  refine ⟨(pulled_smooth (g := c ∘ p) hk hg).congr_of_eventuallyEq he,?_⟩
  intro v w
  have hd (u) : fderiv ℝ (c ∘ p) x u = D E B p x u :=
    (d_comp hc (hp.contMDiffAt (ho.mem_nhds hx)) u).trans (chart_center s _)
  rw [he.fderiv_eq,pulled_curvature (g := c ∘ p) hk hg,hd,hd]
  rfl

/-- The real Chern form represents i/(2π) times the Chern curvature. -/
def c₁ : Subfibrations.TwoForm B S := fun s =>
  (-(4 * Real.pi)⁻¹) • levi (L.weightChart s s) (chartAt B s s)

theorem type_c₁ : Subfibrations.TypeEleven (baseComplex B S) L.c₁ := by
  intro s v w
  have hs := mem_chart_source B s
  have hh : (chartAt B s).symm (chartAt B s s) ∈ L.U s := by
    rw [(chartAt B s).left_inv hs]
    exact L.center s
  have hk := L.chart_log s ((chartAt B s).map_source hs) hh
  exact congrArg ((-(4 * Real.pi)⁻¹) * ·) (levi_type hk v w)

end Atlas
end NonlinearBKNMorphism.Bochner.Line
