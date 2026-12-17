import ComplexFiberBundle.Geometry.HodgeVariation.HolLine

noncomputable section
open Filter Topology Set
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.HolLine

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*}
    {B : HolLine X ι} {n : X → ℤ} {f : ι → X → ℂ}

/-- The order of a meromorphic section is unchanged under an analytic
local parameter with nonzero derivative. -/
theorem Section.otherChart' (hf : B.Section n f) (i : ι) (e : OpenPartialHomeomorph X ℂ)
    (z : ℂ) (hz : z ∈ e.target) (hi : e.symm z ∈ B.U i)
    (ha : AnalyticAt ℂ ((chartAt ℂ (e.symm z)) ∘ e.symm) z)
    (hd : deriv ((chartAt ℂ (e.symm z)) ∘ e.symm) z ≠ 0) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, w ≠ z ∨ n (e.symm z) = 0 →
        f i (e.symm w) = (w - z) ^ n (e.symm z) * h w := by
  let x := e.symm z
  let v := chartAt ℂ x
  let t := v ∘ e.symm
  obtain ⟨g,hg,hg0,hg'⟩ := hf.2 i x hi
  have hs : dslope t z z ≠ 0 := by rw [dslope_same]; exact hd
  let h := fun w => dslope t z w ^ n x * g (t w)
  refine ⟨h,((ha.dslope z).zpow hs).mul (hg.comp (f := t) ha),
    mul_ne_zero (zpow_ne_zero _ hs) hg0,?_⟩
  have hv : e.symm z ∈ v.source := mem_chart_source _ _
  have ht : ∀ᶠ w in 𝓝 z, t w ≠ t z ∨ n x = 0 →
      f i (v.symm (t w)) = (t w - t z) ^ n x * g (t w) :=
    ha.continuousAt.eventually hg'
  filter_upwards [ht,e.open_target.mem_nhds hz,
    (e.continuousAt_symm hz).eventually (v.open_source.mem_nhds hv)] with w hw hw' hm
  intro he
  have hn : t w ≠ t z ∨ n x = 0 := by
    refine he.imp_left fun hwz heq => ?_
    exact hwz (e.symm.injOn hw' hz (v.injOn hm hv heq))
  have hs' : v.symm (t w) = e.symm w := v.left_inv hm
  have heq : (w - z) * dslope t z w = t w - t z := sub_smul_dslope t z w
  change f i (e.symm w) = (w - z) ^ n x * (dslope t z w ^ n x * g (t w))
  rw [← mul_assoc,← mul_zpow,heq,← hw hn,hs']

/-- In a pair of compatible complex charts the transition and its inverse
have nonzero derivative, so the same integer is the local divisor order. -/
theorem Section.otherChart (hf : B.Section n f) (i : ι) (e : OpenPartialHomeomorph X ℂ)
    (z : ℂ) (hz : z ∈ e.target) (hi : e.symm z ∈ B.U i)
    (ha : AnalyticAt ℂ ((chartAt ℂ (e.symm z)) ∘ e.symm) z)
    (hb : AnalyticAt ℂ (e ∘ (chartAt ℂ (e.symm z)).symm)
      (chartAt ℂ (e.symm z) (e.symm z))) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, w ≠ z ∨ n (e.symm z) = 0 →
        f i (e.symm w) = (w - z) ^ n (e.symm z) * h w := by
  let v := chartAt ℂ (e.symm z)
  let t := v ∘ e.symm
  let s := e ∘ v.symm
  have hv : e.symm z ∈ v.source := mem_chart_source _ _
  have he : s ∘ t =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz,
      (e.continuousAt_symm hz).eventually (v.open_source.mem_nhds hv)] with w hw hm
    exact (congrArg e (v.left_inv hm)).trans (e.right_inv hw)
  have hs : DifferentiableAt ℂ s (t z) := hb.differentiableAt
  have hd : deriv s (t z) * deriv t z = 1 := by
    rw [← deriv_comp z hs ha.differentiableAt,he.deriv_eq,deriv_id]
  apply hf.otherChart' i e z hz hi ha
  intro hzero
  change deriv t z = 0 at hzero
  rw [hzero,mul_zero] at hd
  exact zero_ne_one hd

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.HolLine
end
