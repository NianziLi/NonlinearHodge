import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative

/-!
# Differentiating a holomorphic family in a real parameter

The Cauchy–Riemann equation in the space variable can be
differentiated in a real parameter. Symmetry of the second derivative
then gives the corresponding equation for the parameter derivative.
Apply this in arbitrary fiber coordinates to the inverse orbit map.
-/

noncomputable section

namespace NonlinearBKNMorphism.Coupling.Associated

open Filter NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff

variable {L E V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]


/-- At a fixed spatial point, complex differentiability of the slices
for all nearby parameters suffices. -/
theorem differentiableAt_parameter_deriv {f : L → E → V} {p : L} {x : E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,x))
    (hh : ∀ᶠ r in 𝓝 p, DifferentiableAt ℂ (f r) x) (a : L) :
    DifferentiableAt ℂ (fun z => fderiv ℝ (fun r => f r z) p a) x := by
  let F := Function.uncurry f
  let D := fderiv ℝ F
  have h : ∀ᶠ z in 𝓝 (p,x), DifferentiableAt ℝ F z :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt (by simp)
  have d : DifferentiableAt ℝ D (p,x) :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have s : IsSymmSndFDerivAt ℝ F (p,x) := hf.isSymmSndFDerivAt (by simp)
  have l (z : E) := (hasFDerivAt_id (𝕜 := ℝ) (x := p)).prodMk (hasFDerivAt_const z p (𝕜 := ℝ))
  have r (t : L) := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x := x))
  have el : (fun z => fderiv ℝ (fun t => f t z) p a) =ᶠ[𝓝 x] (fun z => D (p,z) (a,0)) := by
    filter_upwards [(r p).continuousAt.eventually h] with z hz
    exact DFunLike.congr_fun (hz.hasFDerivAt.comp p (l z)).fderiv a
  have er (v : E) : (fun t => fderiv ℝ (f t) x v) =ᶠ[𝓝 p] (fun t => D (t,x) (0,v)) := by
    filter_upwards [(l x).continuousAt.eventually h] with t ht
    exact DFunLike.congr_fun (ht.hasFDerivAt.comp x (r t)).fderiv v
  have dl := ((d.hasFDerivAt.comp (f := fun z => (p,z)) x (r p)).clm_apply
    (hasFDerivAt_const (a,0) x)).congr_of_eventuallyEq el
  have dr (v : E) := ((d.hasFDerivAt.comp (f := fun t => (t,x)) p (l x)).clm_apply
    (hasFDerivAt_const (0,v) p)).congr_of_eventuallyEq (er v)
  have exchange (v : E) :
      fderiv ℝ (fun z => fderiv ℝ (fun t => f t z) p a) x v =
        fderiv ℝ (fun t => fderiv ℝ (f t) x v) p a := by
    rw [dl.fderiv,(dr v).fderiv]
    change D (p,x) 0 + fderiv ℝ D (p,x) (0,v) (a,0) =
      D (p,x) 0 + fderiv ℝ D (p,x) (a,0) (0,v)
    exact congrArg (D (p,x) 0 + ·) (s.eq (0,v) (a,0))
  apply differentiableAt_complex_of_real dl.differentiableAt
  intro v
  rw [exchange, exchange]
  let C : V →L[ℝ] V := (Complex.I • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have he : (fun t => fderiv ℝ (f t) x (Complex.I • v)) =ᶠ[𝓝 p]
      C ∘ (fun t => fderiv ℝ (f t) x v) := by
    filter_upwards [hh] with t ht
    simp only [Function.comp_apply, (ht.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ (f t) x) Complex.I v
  have hd := (C.hasFDerivAt.comp p (dr v).differentiableAt.hasFDerivAt).congr_of_eventuallyEq he
  exact DFunLike.congr_fun hd.fderiv a


variable {K Y : Type*} [Group K] [TopologicalSpace K] [ChartedSpace L K]
    [LieGroup 𝓘(ℝ,L) ∞ K] [TopologicalSpace Y] [ChartedSpace E Y] [MulAction K Y]
    [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ K Y]

local notation "IL" => 𝓘(ℝ,L)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "CE" => 𝓘(ℂ,E)
local notation "CV" => 𝓘(ℂ,V)

omit [NormedSpace ℂ E] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ V] in
private theorem parameter_orbit {g : Y → V} {y : Y}
    (hg : MDifferentiableAt IE IV g y) (a : L) :
    fderiv ℝ (fun t => g (((chartAt L (1 : K)).symm t)⁻¹ • y)) (chartAt L (1 : K) 1) a =
      mfderiv IE IV g y (fundamental K L E y a) := by
  have ho := (smooth_inverse_orbit (K := K) (L := L) (E := E) y).mdifferentiable (by simp) 1
  have hp : MDifferentiableAt IE IV g ((1 : K)⁻¹ • y) := by simpa using hg
  refine (coord_deriv (hp.comp 1 ho) a).trans ?_
  refine (DFunLike.congr_fun (mfderiv_comp 1 hp ho) a).trans ?_
  change mfderiv IE IV g ((1 : K)⁻¹ • y) (fundamental K L E y a) = _
  rw [inv_one,one_smul]

variable [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]

/-- For any local holomorphic map into a complex model, its real
differential on a fundamental field is holomorphic. The map only has
to be smooth as a real map at the specified point. -/
theorem fundamental_holomorphic {g : Y → V} {y : Y}
    (hact : ∀ k : K, MDifferentiable CE CE (fun z : Y => k • z))
    (hg : ContMDiffAt IE IV ∞ g y)
    (hh : ∀ᶠ z in 𝓝 y, MDifferentiableAt CE CV g z) (a : L) :
    MDifferentiableAt CE CV
      (fun z => (show V from mfderiv IE IV g z (fundamental K L E z a))) y := by
  let c := chartAt L (1 : K)
  let p := c 1
  let e := chartAt E y
  let x := e y
  let f : L → E → V := fun t v => g ((c.symm t)⁻¹ • e.symm v)
  have hp : c.symm p = 1 := c.left_inv (mem_chart_source _ _)
  have hx : e.symm x = y := e.left_inv (mem_chart_source _ _)
  have hc : ContMDiffAt IL IL ∞ c.symm p :=
    (contMDiffOn_chart_symm (I := IL) (x := (1 : K))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have he : ContMDiffAt IE IE ∞ e.symm x :=
    (contMDiffOn_chart_symm (I := IE) (x := y)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (p,x) := by
    have h₁ : ContMDiffAt 𝓘(ℝ,L × E) IL ∞ (fun t => c.symm t.1) (p,x) :=
      hc.comp (f := Prod.fst) (p,x) contDiffAt_fst.contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ,L × E) IE ∞ (fun t => e.symm t.2) (p,x) :=
      he.comp (f := Prod.snd) (p,x) contDiffAt_snd.contMDiffAt
    have h₃ : ContMDiffAt 𝓘(ℝ,L × E) IE ∞
        (fun t => (c.symm t.1)⁻¹ • e.symm t.2) (p,x) := h₁.inv.smul h₂
    apply ContMDiffAt.contDiffAt
    refine ContMDiffAt.comp (g := g) (p,x) ?_ h₃
    change ContMDiffAt IE IV ∞ g ((c.symm p)⁻¹ • e.symm x)
    rwa [hp,hx,inv_one,one_smul]
  have hz : ∀ᶠ t in 𝓝 p, DifferentiableAt ℂ (f t) x := by
    have ht : ContinuousAt (fun t => (c.symm t)⁻¹ • e.symm x) p :=
      (smooth_inverse_orbit (K := K) (L := L) (E := E) (e.symm x)).continuous.continuousAt.comp
        hc.continuousAt
    have hd : ∀ᶠ z in 𝓝 ((c.symm p)⁻¹ • e.symm x), MDifferentiableAt CE CV g z := by
      rwa [hp,hx,inv_one,one_smul]
    filter_upwards [ht.eventually hd] with t h
    have h₁ := (mdifferentiable_chart (I := CE) y).symm.mdifferentiableAt
      (e.map_source (mem_chart_source _ _))
    apply MDifferentiableAt.differentiableAt
    exact h.comp x ((hact (c.symm t)⁻¹ (e.symm x)).comp x h₁)
  have d := differentiableAt_parameter_deriv hf hz a
  apply (d.mdifferentiableAt.comp y
    ((mdifferentiable_chart (I := CE) y).mdifferentiableAt
      (mem_chart_source _ _))).congr_of_eventuallyEq
  have hd := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hg.of_le (by simp))
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ _),hd] with z h hz
  change mfderiv IE IV g z (fundamental K L E z a) =
    fderiv ℝ (fun t => g ((c.symm t)⁻¹ • e.symm (e z))) p a
  rw [e.left_inv h]
  exact (parameter_orbit (K := K) (hz.mdifferentiableAt (by simp)) a).symm


/-- In any holomorphic chart the fundamental field has
complex-differentiable coefficients throughout the chart target. -/
theorem fundamental_in_chart
    (hact : ∀ k : K, MDifferentiable CE CE (fun z : Y => k • z))
    (x : Y) (a : L) (z : E) (hz : z ∈ (chartAt E x).target) :
    DifferentiableAt ℂ
      (fun t => (show E from mfderiv IE IE (chartAt E x) ((chartAt E x).symm t)
        (fundamental K L E ((chartAt E x).symm t) a))) z := by
  let e := chartAt E x
  have hs := e.open_source.mem_nhds (e.map_target hz)
  have hg : ContMDiffAt IE IE ∞ e (e.symm z) :=
    (contMDiffOn_chart (I := IE) (x := x)).contMDiffAt hs
  have hh : ∀ᶠ u in 𝓝 (e.symm z), MDifferentiableAt CE CE e u := by
    filter_upwards [hs] with u hu
    exact (mdifferentiable_chart x).mdifferentiableAt hu
  have hi := (mdifferentiable_chart (I := CE) x).symm.mdifferentiableAt hz
  exact ((fundamental_holomorphic hact hg hh a).comp z hi).differentiableAt

end NonlinearBKNMorphism.Coupling.Associated
