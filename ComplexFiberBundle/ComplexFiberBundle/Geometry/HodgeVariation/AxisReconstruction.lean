import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionOrbit

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
open FramedJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {j k k' : (ℂ × Z) →L[ℝ] (ℂ × Z)} {φ θ θ' : (ℂ × Z) →L[ℝ] Z}

structure AxisPair (k : (ℂ × Z) →L[ℝ] (ℂ × Z)) (θ : (ℂ × Z) →L[ℝ] Z) : Prop where
  square : ∀ x, k (k x) = -x
  type : ∀ x, θ (k x) = Complex.I • θ x
  vertical : ∀ y, k (0,y) = (0,Complex.I • y) ∧ θ (0,y) = 0

theorem AxisPair.formula (h : AxisPair j φ) (h₀ : ∀ x, j x = Complex.I • x)
    (h' : AxisPair k θ) (hu : IsUnit (factor j k)) (a : ℂ) (y : Z) :
    logJ j k (a,y) = (star a) • logJ j k (1,0) ∧
    logForm j k φ θ (a,y) = a • logForm j k φ θ (1,0) := by
  have hv (v : Z) : logJ j k (0,v) = 0 ∧ logForm j k φ θ (0,v) = 0 := by
    have he : k (0,v) = j (0,v) := (h'.vertical v).1.trans (h.vertical v).1.symm
    have hs : factor j k (0,v) = (0,v) := by
      have ht : factor j k (0,v) = factor j j (0,v) := by
        rw [factor_apply,factor_apply,(h.vertical v).1,(h'.vertical _).1,(h.vertical _).1]
      rw [ht,factor_center h.square]
      rfl
    constructor
    · change Ring.inverse (factor j k) (k (0,v) - j (0,v)) = 0
      rw [he,sub_self,map_zero]
    · change θ (factor j k (0,v)) - φ (0,v) = 0
      rw [hs,(h'.vertical _).2,(h.vertical _).2,sub_self]
  have hm (x) : logJ j k (Complex.I • x) = -(Complex.I • logJ j k x) := by
    rw [← h₀ x,anti_log h.square h'.square hu,h₀]
  have hp (x) : logForm j k φ θ (Complex.I • x) + (logJ j k x).1 • (0 : Z) =
      Complex.I • logForm j k φ θ x := by
    rw [smul_zero,add_zero,← h₀ x,type_log h.square h'.square h.type h'.type]
  simpa only [smul_zero,sub_zero,add_zero] using variation_type _ _ _ hm hp hv a y

theorem AxisPair.unique (h : AxisPair j φ) (h₀ : ∀ x, j x = Complex.I • x)
    (h₁ : AxisPair k θ) (h₂ : AxisPair k' θ')
    (hu : IsUnit (factor j k)) (hv : IsUnit (factor j k'))
    (he : (logJ j k (1,0),logForm j k φ θ (1,0)) =
      (logJ j k' (1,0),logForm j k' φ θ' (1,0))) :
    k = k' ∧ θ = θ' := by
  have hm : logJ j k = logJ j k' := by
    apply ContinuousLinearMap.ext
    rintro ⟨a,y⟩
    rw [(h.formula h₀ h₁ hu a y).1,(h.formula h₀ h₂ hv a y).1,(Prod.mk.inj he).1]
  have hp : logForm j k φ θ = logForm j k' φ θ' := by
    apply ContinuousLinearMap.ext
    rintro ⟨a,y⟩
    rw [(h.formula h₀ h₁ hu a y).2,(h.formula h₀ h₂ hv a y).2,(Prod.mk.inj he).2]
  constructor
  · rw [← exp_logJ h.square h₁.square hu,hm,exp_logJ h.square h₂.square hv]
  · rw [← exp_logForm (φ := φ) (θ := θ) h.square h₁.square hu,hm,hp,exp_logForm h.square h₂.square hv]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential
end
