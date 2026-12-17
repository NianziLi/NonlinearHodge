import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange
import ComplexFiberBundle.Geometry.HodgeVariation.CTWProductTwist

noncomputable section
open Complex Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000

variable {a b n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T₀ : W ≃L[ℝ] Coord n) {m : Coord a → Coord b}
    {E : Coord b × W → ℝ} {e : Coord a × W → ℝ}

/-- Pull back the energy Levi form along a holomorphic change of base
with the marked character unchanged. The two bases may have different
dimensions, and this also applies at critical points of the base map. -/
theorem energy_germ_base_change (hm : AnalyticAt ℂ m 0) (h₀ : m 0 = 0)
    (hE : ContDiffAt ℝ 2 E (0,0)) (he : e =ᶠ[𝓝 (0,0)] E ∘ Prod.map m id)
    (u v : Coord a × W) :
    energyLeviTwoForm e (teichI a) (characterI T₀) (0,0) u v =
      energyLeviTwoForm E (teichI b) (characterI T₀) (0,0)
        (fderiv ℝ m 0 u.1,u.2) (fderiv ℝ m 0 v.1,v.2) := by
  have dm : ContDiffAt ℂ 2 m 0 := hm.contDiffAt
  have dg : ContDiffAt ℝ 2 (Prod.map m (id : W → W)) (0,0) :=
    (dm.restrict_scalars ℝ).prodMap contDiffAt_id
  have diff (q : Coord a × W) (h : ContDiffAt ℂ 2 m q.1) :
      fderiv ℝ (Prod.map m (id : W → W)) q =
        (fderiv ℝ m q.1).prodMap (ContinuousLinearMap.id ℝ W) :=
    (HasFDerivAt.prodMap q ((h.restrict_scalars ℝ).differentiableAt
      (by norm_num)).hasFDerivAt (hasFDerivAt_id _)).fderiv
  have hol : ∀ᶠ q : Coord a × W in 𝓝 (0,0), ∀ x : Coord a × W,
      fderiv ℝ (Prod.map m id) q (((teichI a).prodMap (characterI T₀ q.2)) x) =
        ((teichI b).prodMap (characterI T₀ (Prod.map m id q).2))
          (fderiv ℝ (Prod.map m id) q x) := by
    have hp : ContinuousAt Prod.fst ((0 : Coord a),(0 : W)) := continuousAt_fst
    filter_upwards [hp.tendsto.eventually (dm.eventually (by simp))] with q hq x
    rw [diff q hq]
    refine Prod.ext ?_ rfl
    change fderiv ℝ m q.1 (I • x.1) = I • fderiv ℝ m q.1 x.1
    rw [(hq.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]
    exact (fderiv ℂ m q.1).map_smul I x.1
  have hg : Prod.map m (id : W → W) (0,0) = (0,0) := Prod.ext h₀ rfl
  have dE : ContDiffAt ℝ 2 E (Prod.map m (id : W → W) (0,0)) := hg.symm ▸ hE
  have dI : DifferentiableAt ℝ (characterI T₀) (Prod.map m (id : W → W) (0,0)).2 :=
    differentiableAt_const _
  have h := energyLeviTwoForm_changeCoordinates (teichI a) (characterI T₀)
    (teichI b) (characterI T₀) dg dE dI he hol u v
  rw [hg,diff (0,0) dm] at h
  exact h

/-- The vertical test vector remains unchanged under the base map. -/
theorem mixed_energy_germ_real (hm : AnalyticAt ℂ m 0) (h₀ : m 0 = 0)
    (hE : ContDiffAt ℝ 2 E (0,0)) (he : e =ᶠ[𝓝 (0,0)] E ∘ Prod.map m id)
    (u : Coord a × W) (w : W) :
    energyLeviTwoForm e (teichI a) (characterI T₀) (0,0) u (0,w) =
      energyLeviTwoForm E (teichI b) (characterI T₀) (0,0)
        (fderiv ℝ m 0 u.1,u.2) (0,w) := by
  simpa only [map_zero] using energy_germ_base_change T₀ hm h₀ hE he u (0,w)

theorem mixed_energy_germ (hm : AnalyticAt ℂ m 0) (h₀ : m 0 = 0)
    (hE : ContDiffAt ℝ 2 E (0,0)) (he : e =ᶠ[𝓝 (0,0)] E ∘ Prod.map m id)
    (u : Coord a × W) (w : W) :
    energyLeviTwoForm e (teichI a) (characterI T₀) (0,0) u (0,w) =
      energyLeviTwoForm E (teichI b) (characterI T₀) (0,0)
        (fderiv ℂ m 0 u.1,u.2) (0,w) := by
  rw [mixed_energy_germ_real T₀ hm h₀ hE he,hm.differentiableAt.fderiv_restrictScalars ℝ]
  rfl

/-- In the marked product, the mixed Levi pairing with a vertical vector
only uses the differential of the classifying map on the base velocity. -/
theorem mixed_energy_pullback (hm : AnalyticAt ℂ m 0) (h₀ : m 0 = 0)
    (hE : ContDiffAt ℝ 2 E (0,0)) (u : Coord a × W) (w : W) :
    energyLeviTwoForm (E ∘ Prod.map m id) (teichI a) (characterI T₀) (0,0) u (0,w) =
      energyLeviTwoForm E (teichI b) (characterI T₀) (0,0)
        (fderiv ℂ m 0 u.1,u.2) (0,w) :=
  mixed_energy_germ T₀ hm h₀ hE (Filter.EventuallyEq.rfl) u w

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
