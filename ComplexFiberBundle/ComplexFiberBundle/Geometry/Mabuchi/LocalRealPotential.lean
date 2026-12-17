import Mathlib
import ComplexFiberBundle.Topology.Coverings.SmoothHomotopyPrimitive
import ComplexFiberBundle.Geometry.Mabuchi.NormalizedMabuchiPullback
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates
import ComplexFiberBundle.Cohomology.Dolbeault.DolbeaultPoincare

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open private modelPull smoothModelPull closedModelPull integrateCylinder spaceLine evalTwo
  from ComplexFiberBundle.Topology.Coverings.SmoothHomotopyPrimitive

variable {n : ℕ} {U : Set (Coord n)} {A : Coord n → Bilinear n}

private theorem local_skew (ha : LocalKahler U A) {z : Coord n} (hz : z ∈ U)
    (v w : Coord n) : A z v w = -A z w v := by
  have h := (ha.2.2 z hz).1
  have e := h (v+w)
  simp only [map_add,add_apply,h,zero_add,add_zero] at e
  linarith

private theorem local_closed (ho : IsOpen U) (ha : LocalKahler U A)
    {z : Coord n} (hz : z ∈ U) : closedAt A z := by
  have hd := (ha.1.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have diff (u v w : Coord n) : fderiv ℝ A z u v w = -fderiv ℝ A z u w v := by
    have he : evalTwo v w ∘ A =ᶠ[𝓝 z] -(evalTwo w v ∘ A) := by
      filter_upwards [ho.mem_nhds hz] with x hx
      exact local_skew ha hx v w
    have h₁ := (evalTwo v w).hasFDerivAt.comp z hd.hasFDerivAt
    have h₂ := (evalTwo w v).hasFDerivAt.comp z hd.hasFDerivAt
    have e := he.fderiv_eq (𝕜 := ℝ)
    rw [h₁.fderiv,h₂.neg.fderiv] at e
    exact congrArg (fun L : Coord n →L[ℝ] ℝ => L u) e
  intro u v w
  have h := (ha.2.2 z hz).2.2.2 u v w
  rw [diff v w u] at h
  linarith

/-- The local real Poincaré primitive of a Kähler form, constructed by
contracting a coordinate ball to its center. -/
theorem local_real_primitive (ho : IsOpen U) (ha : LocalKahler U A)
    {z : Coord n} (hz : z ∈ U) :
    ∃ V : Set (Coord n), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∃ b : Coord n → Coord n →L[ℝ] ℝ, ContDiffOn ℝ ∞ b V ∧
        ∀ y ∈ V, ∀ v w, fderiv ℝ b y v w - fderiv ℝ b y w v = A y v w := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  let g : ℝ × Coord n → Coord n := fun p => (1 - p.1) • z + p.1 • p.2
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hin (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) (x : Coord n) (hx : x ∈ ball z r) :
      g (t,x) ∈ U := by
    rw [uIcc_of_le zero_le_one] at ht
    exact hs ((convex_ball z r) (mem_ball_self hr) hx (sub_nonneg.mpr ht.2) ht.1
      (by ring : 1 - t + t = 1))
  have hv (t : ℝ) (x u : Coord n) : fderiv ℝ g (t,x) (0,u) = t • u := by
    have h₁ := ((hg.differentiable (by simp) (t,x)).hasFDerivAt.comp x (spaceLine t x)).fderiv
    have h₂ : HasFDerivAt (g ∘ fun y => (t,y)) (t • ContinuousLinearMap.id ℝ (Coord n)) x :=
      ((hasFDerivAt_id x).const_smul t).const_add ((1 - t) • z)
    exact congrArg (fun L : Coord n →L[ℝ] Coord n => L u) (h₁.symm.trans h₂.fderiv)
  have hp (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) (x : Coord n) (hx : x ∈ ball z r) :
      ContDiffAt ℝ ∞ (modelPull A g) (t,x) ∧ closedAt (modelPull A g) (t,x) := by
    have h := hin t ht x hx
    have hs' := ha.1.contDiffAt (ho.mem_nhds h)
    exact ⟨smoothModelPull hs' hg.contDiffAt,
      closedModelPull hs' hg.contDiffAt (local_skew ha h) (local_closed ho ha h)⟩
  obtain ⟨h₁,h₂⟩ := integrateCylinder isOpen_ball (modelPull A g) hp
  refine ⟨ball z r,isOpen_ball,mem_ball_self hr,hs,_,h₁,?_⟩
  intro x hx u v
  rw [h₂ x hx]
  change A (g (1,x)) (fderiv ℝ g (1,x) (0,u)) (fderiv ℝ g (1,x) (0,v)) -
    A (g (0,x)) (fderiv ℝ g (0,x) (0,u)) (fderiv ℝ g (0,x) (0,v)) = _
  rw [hv,hv,hv,hv]
  simp [g]

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end


noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NonlinearHodge.PaperGeometry.LocalDolbeault
open NonlinearHodge.PaperGeometry.TangentForms
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK (curv curv_apply)

variable {n : ℕ} {U : Set (Coord n)} {b : Coord n → Coord n →L[ℝ] ℝ}
    {A : Coord n → Bilinear n}

private def antiReal (L : Coord n →L[ℝ] ℝ) : AntiOne (Coord n) ℂ where
  toFun := antiPart ((2 : ℂ) • (Complex.ofRealCLM.comp L))
  map_add' u v := map_add _ u v
  map_smul' c v := antiPart_smul _ c v

private def antiEval (v : Coord n) : (Coord n →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ v) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (Complex.I • v))

private theorem antiReal_eval (L : Coord n →L[ℝ] ℝ) (v : Coord n) :
    antiReal L v = antiEval v L := by
  change antiPart ((2 : ℂ) • (Complex.ofRealCLM.comp L)) v =
    (L v : ℂ) + Complex.I * (L (Complex.I • v) : ℂ)
  simp only [antiPart_apply,smul_eq_mul,smul_apply,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply]
  ring

private theorem antiReal_smooth (hb : ContDiffOn ℝ ∞ b U) (v : Coord n) :
    ContDiffOn ℝ ∞ (fun y => antiReal (b y) v) U := by
  simp only [antiReal_eval]
  exact (antiEval v).contDiff.comp_contDiffOn hb

private theorem antiReal_closed {x : Coord n} (hb : DifferentiableAt ℝ b x)
    (he : ∀ u v, fderiv ℝ b x u v - fderiv ℝ b x v u = A x u v)
    (hi : ∀ u v, A x (Complex.I • u) (Complex.I • v) = A x u v)
    (u v : Coord n) : dbarOne (fun z t => antiReal (b z) t) x u v = 0 := by
  have hc (w t : Coord n) : fderiv ℝ (fun y => antiReal (b y) t) x w =
      (fderiv ℝ b x w t : ℂ) + Complex.I * (fderiv ℝ b x w (Complex.I • t) : ℂ) := by
    simp only [antiReal_eval]
    change fderiv ℝ (antiEval t ∘ b) x w = _
    rw [((antiEval t).hasFDerivAt.comp x hb.hasFDerivAt).fderiv]
    rfl
  have h₁ := hi u v
  have h₂ := hi u (Complex.I • v)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at h₂
  rw [dbarOne,dbar,dbar,antiPart_apply,antiPart_apply]
  apply sub_eq_zero.mpr
  apply congrArg (fun t : ℂ => (2 : ℂ)⁻¹ • t)
  rw [hc,hc,hc,hc]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;>
    linarith [he u v,he (Complex.I • u) (Complex.I • v),he u (Complex.I • v),
      he (Complex.I • u) v]

private theorem curv_of_real_primitive {F : Coord n → ℂ} {x : Coord n}
    (hF : ContDiff ℝ ∞ F) (hb : DifferentiableAt ℝ b x)
    (he : ∀ u v, fderiv ℝ b x u v - fderiv ℝ b x v u = A x u v)
    (hf : ∀ᶠ y in 𝓝 x, ∀ v, dbar F y v = antiReal (b y) v) :
    curv (fun y => (F y).im) x = A x := by
  let s := Complex.reCLM ∘ F
  let t := Complex.imCLM ∘ F
  have hs : ContDiff ℝ ∞ s := Complex.reCLM.contDiff.comp hF
  have ht : ContDiff ℝ ∞ t := Complex.imCLM.contDiff.comp hF
  have heq (v : Coord n) :
      (fun y => fderiv ℝ s y v - fderiv ℝ t y (Complex.I • v)) =ᶠ[𝓝 x]
      (fun y => 2 * b y v) := by
    filter_upwards [hf] with y hy
    have h := hy v
    rw [dbar,antiPart_apply,antiReal_eval,smul_eq_mul] at h
    have e := congrArg Complex.re (inv_mul_eq_iff_eq_mul₀ (by norm_num : (2:ℂ) ≠ 0) |>.mp h)
    change (fderiv ℝ F y v + Complex.I • fderiv ℝ F y (Complex.I • v)).re =
      (2 * ((b y v : ℂ) + Complex.I * (b y (Complex.I • v) : ℂ))).re at e
    unfold s t
    rw [(Complex.reCLM.hasFDerivAt.comp y (hF.differentiable (by simp) y).hasFDerivAt).fderiv,
      (Complex.imCLM.hasFDerivAt.comp y (hF.differentiable (by simp) y).hasFDerivAt).fderiv]
    change (fderiv ℝ F y v).re - (fderiv ℝ F y (Complex.I • v)).im = 2 * b y v
    simpa [Complex.mul_re,sub_eq_add_neg] using e
  have hd (u v : Coord n) :
      fderiv ℝ (fderiv ℝ s) x u v - fderiv ℝ (fderiv ℝ t) x u (Complex.I • v) =
      2 * fderiv ℝ b x u v := by
    have h₁ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      (((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
    have h₂ := (ContinuousLinearMap.apply ℝ ℝ (Complex.I • v)).hasFDerivAt.comp x
      (((ht.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt)
    have h₃ := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hb.hasFDerivAt).const_mul 2
    have he' := (heq v).fderiv_eq (𝕜 := ℝ)
    have eq := (h₁.sub h₂).fderiv.symm.trans (he'.trans h₃.fderiv)
    exact congrArg (fun L : Coord n →L[ℝ] ℝ => L u) eq
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change curv t x u v = _
  rw [curv_apply,← he u v]
  have hsym : fderiv ℝ (fderiv ℝ s) x u v = fderiv ℝ (fderiv ℝ s) x v u :=
    (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  linarith [hd u v,hd v u]

/-- An exact real two-form of type (1,1) has a local real potential.
Only the real one-form needs a local smoothness assumption. -/
theorem potential_of_real_primitive (ho : IsOpen U) (hb : ContDiffOn ℝ ∞ b U)
    (he : ∀ x ∈ U, ∀ u v, fderiv ℝ b x u v - fderiv ℝ b x v u = A x u v)
    (hi : ∀ x ∈ U, ∀ u v, A x (Complex.I • u) (Complex.I • v) = A x u v)
    {z : Coord n} (hz : z ∈ U) :
    ∃ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ᶠ x in 𝓝 z, curv ψ x = A x := by
  have hd (x) (hx : x ∈ U) := (hb.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨V,hV,hz',hs,F,hF,hsol⟩ :=
    local_primitive_of_closed_form ho (fun y => antiReal (b y)) (antiReal_smooth hb)
      (fun x hx => antiReal_closed (hd x hx) (he x hx) (hi x hx)) hz
  refine ⟨fun y => (F y).im,Complex.imCLM.contDiff.comp hF,?_⟩
  filter_upwards [hV.mem_nhds hz'] with x hx
  exact curv_of_real_primitive hF (hd x (hs hx)) (he x (hs hx))
    (Filter.eventually_of_mem (hV.mem_nhds hx) hsol)

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end


noncomputable section
open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK (curv)

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y]

/-- Each Kähler chart has a local real potential of the given curvature,
with a smooth extension to the whole coordinate space. -/
theorem local_real_potential {Ω : Forms n Y} (hΩ : Kahler Ω) (c : Patch n Y)
    {z : Coord n} (hz : z ∈ c.dom) :
    ∃ ψ : Coord n → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ᶠ x in 𝓝 z, curv ψ x = Ω c x := by
  obtain ⟨V,hV,hz',hs,b,hb,he⟩ := local_real_primitive c.openDom (hΩ.1 c) hz
  exact potential_of_real_primitive hV hb he (fun x hx => ((hΩ.1 c).2.2 x (hs hx)).2.1) hz'

end ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
end
