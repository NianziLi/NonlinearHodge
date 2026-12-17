import ComplexFiberBundle.Geometry.Mabuchi.KernelGradientLimit

noncomputable section
open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff Topology Convolution NNReal
open NzLean.HolomorphicConnections.FiberSmoothing
namespace ComplexFiberBundle.Geometry.Mabuchi.BBMoll

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def dil (h : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  (h • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem dil_apply (h : ℝ) (p : (ℝ × E)) : dil h p = (h * p.1,p.2) := rfl

def center (h : ℝ) (p : (ℝ × E)) : (ℝ × E) := ((2*h^2+(1-4*h^2)*p.1)/h,p.2)

def slope (h : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) := dil ((1-4*h^2)/h)

theorem center_deriv (h : ℝ) (p : (ℝ × E)) : HasFDerivAt (center h) (slope h) p := by
  have he : (center h : (ℝ × E) → (ℝ × E)) = fun p : (ℝ × E) => (2*h^2/h,(0:E)) + slope h p := by
    funext p
    simp only [center,slope,dil_apply,Prod.mk_add_mk,zero_add]
    congr 1
    ring
  rw [he]
  exact ((slope (E:=E) h).hasFDerivAt).const_add _

theorem dil_slope {h : ℝ} (hp : 0 < h) (p : (ℝ × E)) :
    dil h (slope h p) = ((1-4*h^2)*p.1,p.2) := by
  rw [slope,dil_apply,dil_apply]
  simp only
  congr 1
  field_simp

def dilHomeo (h : ℝ) (hp : 0 < h) : (ℝ × E) ≃ₜ (ℝ × E) where
  toFun := dil h
  invFun := dil h⁻¹
  left_inv p := by simp [dil_apply,inv_mul_cancel_left₀ hp.ne']
  right_inv p := by simp [dil_apply,mul_inv_cancel_left₀ hp.ne']
  continuous_toFun := (dil (E:=E) h).continuous
  continuous_invFun := (dil (E:=E) h⁻¹).continuous

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure] {h D : ℝ}
    {κ : (ℝ × E) → ℝ} {g : (ℝ × E) → ℝ}

def F (μ : Measure (ℝ × E)) (κ : (ℝ × E) → ℝ) (h : ℝ) (g : (ℝ × E) → ℝ) (p : (ℝ × E)) : ℝ :=
  S μ κ (g ∘ dil h) (center h p)

theorem smooth_F (hk : Kernel μ h D κ) (hg : Continuous g) : ContDiff ℝ ∞ (F μ κ h g) := by
  have e : (center h : (ℝ × E) → (ℝ × E)) = fun p : (ℝ × E) => (2*h^2/h,(0:E)) + slope h p := by
    funext p
    simp only [center,slope,dil_apply,Prod.mk_add_mk,zero_add]
    congr 1
    ring
  exact (hk.smooth_S (hg.comp (dil (E:=E) h).continuous)).comp
    (show ContDiff ℝ ∞ (center h : (ℝ × E) → (ℝ × E)) by rw [e]; exact contDiff_const.add (slope (E:=E) h).contDiff)

theorem fderiv_F (hk : Kernel μ h D κ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hp : 0 < h) (p w : (ℝ × E)) :
    fderiv ℝ (F μ κ h g) p w = S μ κ (fderiv ℝ g ∘ dil h) (center h p) ((1-4*h^2)*w.1,w.2) := by
  have hu := hg.comp (dil (E:=E) h).contDiff
  have he : HasCompactSupport (g ∘ dil h) := hc.comp_homeomorph (dilHomeo h hp)
  have hf := (hk.smooth_S hu.continuous).differentiable (by simp) (center h p)
  change fderiv ℝ (S μ κ (g ∘ dil h) ∘ center h) p w = _
  rw [fderiv_comp _ hf (center_deriv h p).differentiableAt,
    (center_deriv h p).fderiv,LocalRoof.kernel_first hk hu he,ContinuousLinearMap.comp_apply,
    ← dil_slope hp w]
  let l := ContinuousLinearMap.apply ℝ ℝ (slope h w)
  let m := ContinuousLinearMap.apply ℝ ℝ (dil h (slope h w))
  have eq : l ∘ fderiv ℝ (g ∘ dil h) = m ∘ (fderiv ℝ g ∘ dil h) := by
    funext y
    rw [Function.comp_apply,fderiv_comp _ (hg.differentiable (by simp) _) (dil (E:=E) h).differentiableAt,
      (dil (E:=E) h).hasFDerivAt.fderiv]
    rfl
  change (l ∘ S μ κ (fderiv ℝ (g ∘ dil h))) _ = (m ∘ S μ κ (fderiv ℝ g ∘ dil h)) _
  rw [← hk.S_comp (hu.continuous_fderiv (by simp)) l,eq,
    hk.S_comp ((hg.continuous_fderiv (by simp)).comp (dil (E:=E) h).continuous) m]

end ComplexFiberBundle.Geometry.Mabuchi.BBMoll
end
