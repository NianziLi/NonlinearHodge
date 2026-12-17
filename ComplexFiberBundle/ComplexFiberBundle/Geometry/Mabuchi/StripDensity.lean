import ComplexFiberBundle.Geometry.Mabuchi.BBTestRegular
import ComplexFiberBundle.Geometry.Mabuchi.BBKernelData
import Mathlib.Topology.Instances.Matrix
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open WeakGeodesic Delta
namespace ComplexFiberBundle.Geometry.Mabuchi.BB
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open MongeAmpere
open private diffDerivative nearbyDifferentiable from ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

section Jets
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {p : E}

private theorem jet_add (hf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)
    (hg : ContDiffAt ℝ ∞ g p) :
    fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 p] fun y => fderiv ℝ f y + fderiv ℝ g y := by
  filter_upwards [hf,nearbyDifferentiable hg] with y hy hy'
  exact (hy.hasFDerivAt.add hy'.hasFDerivAt).fderiv

private theorem jet_add_iff (hf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)
    (hg : ContDiffAt ℝ ∞ g p) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => f y + g y)) p ↔
      DifferentiableAt ℝ (fderiv ℝ f) p := by
  have he := jet_add hf hg
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    diffDerivative hg
  constructor
  · intro h
    apply (h.sub hd).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    change fderiv ℝ f y = fderiv ℝ (fun z => f z + g z) y - fderiv ℝ g y
    exact eq_sub_iff_add_eq.mpr hy.symm
  · exact fun h => (h.add hd).congr_of_eventuallyEq he

private theorem jet_add_hessian (hf : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y)
    (h : DifferentiableAt ℝ (fderiv ℝ f) p) (hg : ContDiffAt ℝ ∞ g p) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) p =
      fderiv ℝ (fderiv ℝ f) p + fderiv ℝ (fderiv ℝ g) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    diffDerivative hg
  exact (jet_add hf hg).fderiv_eq.trans (h.hasFDerivAt.add hd.hasFDerivAt).fderiv

end Jets

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {ρ : ℕ → ℝ → Forms n Y}
    {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ} {ψ : Y → ℝ}

private theorem jet_slice {f : StripPoint n → ℝ} {p : StripPoint n}
    (hf : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q)
    (h : DifferentiableAt ℝ (fderiv ℝ f) p) :
    DifferentiableAt ℝ (fderiv ℝ (fun z => f (p.1,z))) p.2 := by
  let i := fun z : Coord n => (p.1,z)
  let L := ContinuousLinearMap.inr ℝ ℝ (Coord n)
  have hi (z : Coord n) : HasFDerivAt i L z := hasFDerivAt_prodMk_right p.1 z
  have he : fderiv ℝ (fun z => f (p.1,z)) =ᶠ[𝓝 p.2]
      fun z => (fderiv ℝ f (i z)).comp L := by
    filter_upwards [(hi p.2).continuousAt.tendsto.eventually hf] with z hz
    exact (hz.hasFDerivAt.comp z (hi z)).fderiv
  have hh : DifferentiableAt ℝ (fderiv ℝ f ∘ i) p.2 :=
    h.comp p.2 (hi _).differentiableAt
  exact (hh.clm_comp (differentiableAt_const L)).congr_of_eventuallyEq he

private theorem strip_regular {c : Patch n Y} {t : ℝ} {x : Coord n}
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ c.dom) :
    ∀ᶠ p in 𝓝 (t,x), DifferentiableAt ℝ (localPath c U) p := by
  have ho : IsOpen (Ioo (0:ℝ) 1 ×ˢ c.dom) := isOpen_Ioo.prod c.openDom
  filter_upwards [ho.mem_nhds ⟨ht,hx⟩] with p hp
  exact hd.differentiableAt (ho.mem_nhds hp)

theorem strip_good_iff (hψ : SmoothPotential (n:=n) ψ) (c : Patch n Y)
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom) :
    goodPoint (fun q => localPath c U q + ψ (c.param q.2)) (t,x) ↔
    goodPoint (localPath c U) (t,x) := by
  by_cases he : endTime t
  · exact iff_of_true (.inl he) (.inl he)
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1.lt_of_ne (by rintro e; exact he (.inl e.symm)),
    ht.2.lt_of_ne (by rintro e; exact he (.inr e))⟩
  have hg : ContDiffAt ℝ ∞ (fun q : StripPoint n => ψ (c.param q.2)) (t,x) :=
    ((hψ.2 c).contDiffAt (c.openDom.mem_nhds hx)).comp (f := Prod.snd) (t,x) contDiffAt_snd
  exact or_congr Iff.rfl (jet_add_iff (strip_regular hd hi hx) hg)

private theorem strip_slice_jet (h0 : SmoothPotential (n:=n) (U 0))
    (h1 : SmoothPotential (n:=n) (U 1)) (c : Patch n Y)
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom)
    (hg : goodPoint (localPath c U) (t,x)) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (U t ∘ c.param) y) ∧
      DifferentiableAt ℝ (fderiv ℝ (U t ∘ c.param)) x := by
  by_cases he : endTime t
  · have hu : SmoothPotential (n:=n) (U t) := by
      rcases he with rfl|rfl
      · exact h0
      · exact h1
    have hs := (hu.2 c).contDiffAt (c.openDom.mem_nhds hx)
    exact ⟨nearbyDifferentiable hs,diffDerivative hs⟩
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1.lt_of_ne (by rintro e; exact he (.inl e.symm)),
    ht.2.lt_of_ne (by rintro e; exact he (.inr e))⟩
  have hj := strip_regular hd hi hx
  refine ⟨?_,jet_slice hj (hg.resolve_left he)⟩
  filter_upwards [c.openDom.mem_nhds hx] with y hy
  have hb : DifferentiableAt ℝ (localPath c U) (t,y) :=
    hd.differentiableAt ((isOpen_Ioo.prod c.openDom).mem_nhds ⟨hi,hy⟩)
  exact hb.comp y (hasFDerivAt_prodMk_right t y).differentiableAt

private theorem eval_limit {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {F : ℕ → B →L[ℝ] C} {G : B →L[ℝ] C}
    (h : Tendsto F atTop (𝓝 G)) (v : B) : Tendsto (fun j => F j v) atTop (𝓝 (G v)) :=
  (((ContinuousLinearMap.apply ℝ C v).continuous).tendsto G).comp h

private theorem strip_tendsto_hessian (hs : StripApproximation Ω U V) (c : Patch n Y)
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom)
    (hg : goodPoint (localPath c U) (t,x)) (a b : Coord n) :
    Tendsto (fun j => sliceH (localPath c (V j)) (t,x) a b) atTop
      (𝓝 (sliceH (localPath c U) (t,x) a b)) := by
  have h := hs.compact c {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  by_cases he : endTime t
  · have hh := (h.ends t he).tendsto_at (mem_singleton x)
    exact eval_limit (eval_limit hh a) b
  have hi : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1.lt_of_ne (by rintro e; exact he (.inl e.symm)),
    ht.2.lt_of_ne (by rintro e; exact he (.inr e))⟩
  exact h.space (t,x) ⟨hi,rfl⟩ (hg.resolve_left he) a b

theorem strip_form_tendsto
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hψ : SmoothPotential (n:=n) ψ) (h0 : SmoothPotential (n:=n) (U 0))
    (h1 : SmoothPotential (n:=n) (U 1)) (c : Patch n Y)
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom)
    (hcurv : curv (ψ ∘ c.param) x = Ω c x)
    (hg : goodPoint (localPath c U) (t,x)) (a b : Coord n) :
    Tendsto (fun j => ρ j t c x a b) atTop
      (𝓝 (curv (fun z => localPath c U (t,z) + ψ (c.param z)) x a b)) := by
  obtain ⟨hnear,hjet⟩ := strip_slice_jet h0 h1 c hd ht hx hg
  have he := jet_add_hessian hnear hjet ((hψ.2 c).contDiffAt (c.openDom.mem_nhds hx))
  have hsum : curv (fun z => localPath c U (t,z) + ψ (c.param z)) x a b =
      Ω c x a b + ddc (U t) c x a b := by
    change curv (fun z => (U t ∘ c.param) z + (ψ ∘ c.param) z) x a b = _
    rw [← hcurv,curv_apply,curv_apply,he,ddc,add_apply,add_apply,add_apply,add_apply]
    ring
  rw [hsum]
  have hB := strip_tendsto_hessian hs c ht hx hg b (Complex.I • a)
  have hA := strip_tendsto_hessian hs c ht hx hg a (Complex.I • b)
  have h := (tendsto_const_nhds (x := Ω c x a b)).add ((hB.sub hA).div_const (2:ℝ))
  exact h.congr' (Eventually.of_forall fun j => ((hp j).equation t c x hx a b).symm)

theorem strip_curv_nonneg
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hψ : SmoothPotential (n:=n) ψ) (h0 : SmoothPotential (n:=n) (U 0))
    (h1 : SmoothPotential (n:=n) (U 1)) (c : Patch n Y)
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom)
    (hcurv : curv (ψ ∘ c.param) x = Ω c x)
    (hg : goodPoint (fun q => localPath c U q + ψ (c.param q.2)) (t,x))
    (w : Coord n) :
    0 ≤ curv (fun z => localPath c U (t,z) + ψ (c.param z)) x w (Complex.I • w) := by
  have hg' := (strip_good_iff hψ c hd ht hx).mp hg
  apply ge_of_tendsto (strip_form_tendsto hp hs hψ h0 h1 c hd ht hx hcurv hg' w (Complex.I • w))
  filter_upwards with j
  by_cases hw : w = 0
  · simp [hw]
  · exact ((((hp j).positive t).1 c).2.2 x hx).2.2.1 w hw |>.le

private theorem symplectic_limit {A : ℕ → Bilinear n} {B : Bilinear n}
    (h : ∀ a b, Tendsto (fun j => A j a b) atTop (𝓝 (B a b))) :
    Tendsto (fun j => symplecticDensity (A j)) atTop (𝓝 (symplecticDensity B)) := by
  have hm : Tendsto (fun j => formMatrix (A j)) atTop (𝓝 (formMatrix B)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k =>
      h (realFrame n k) (realFrame n i)
  have hc : Continuous (fun M : Matrix (Fin n × Bool) (Fin n × Bool) ℝ =>
      Real.sqrt |M.det|) := continuous_id.matrix_det.abs.sqrt
  exact (hc.tendsto _).comp hm

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

theorem strip_density_tendsto
    (hp : ∀ j, PotentialPath Ω (ρ j) (V j)) (hs : StripApproximation Ω U V)
    (hψ : SmoothPotential (n:=n) ψ) (h0 : SmoothPotential (n:=n) (U 0))
    (h1 : SmoothPotential (n:=n) (U 1)) (c : Patch n Y)
    (hd : DifferentiableOn ℝ (localPath c U) (Ioo (0:ℝ) 1 ×ˢ c.dom))
    {t : ℝ} {x : Coord n} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ c.dom)
    (hcurv : curv (ψ ∘ c.param) x = Ω c x)
    (hg : goodPoint (localPath c U) (t,x)) :
    let φ := fun q => localPath c U q + ψ (c.param q.2)
    goodPoint φ (t,x) ∧
      Tendsto (fun j => Real.exp (logRatio Ω (ρ j) t (c.param x) + logDens (Ω c) x))
        atTop (𝓝 (symplecticDensity (curv (fun z => φ (t,z)) x))) := by
  refine ⟨(strip_good_iff hψ c hd ht hx).mpr hg,?_⟩
  have h := symplectic_limit (A := fun j => ρ j t c x)
    (B := curv (fun z => localPath c U (t,z) + ψ (c.param z)) x)
    (strip_form_tendsto hp hs hψ h0 h1 c hd ht hx hcurv hg)
  refine h.congr' (Eventually.of_forall ?_)
  intro j
  change symplecticDensity (ρ j t c x) =
    Real.exp (logRatio Ω (ρ j) t (c.param x) + logDens (Ω c) x)
  have he : logRatio Ω (ρ j) t (c.param x) =
      logDens (ρ j t c) x - logDens (Ω c) x :=
    logRatio_chart (hp j).base ((hp j).positive t) c hx
  rw [he,sub_add_cancel]
  exact (Real.exp_log (localDensity_pos _ ((((hp j).positive t).1 c).2.2 x hx).2.2.1)).symm

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
