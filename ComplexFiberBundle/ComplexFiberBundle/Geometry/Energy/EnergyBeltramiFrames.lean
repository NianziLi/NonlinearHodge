import ComplexFiberBundle.Geometry.Energy.SemiharmonicEnergySlope

noncomputable section
open Complex LieAlgebra Filter MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

namespace BeltramiEnergy

/-- The actual moving coframe dz + b dż on the underlying real plane. -/
def coframe (b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + b • Complex.conjCLE.toContinuousLinearMap

theorem coframe_apply (b v : ℂ) : coframe b v = v + b * conj v := rfl

def det (b : ℂ) := 1 - Complex.normSq b

theorem det_pos {b : ℂ} (h : ‖b‖ < 1) : 0 < det b := by
  rw [det,Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg b]

def backward (b : ℂ) : ℂ →L[ℝ] ℂ := ((det b : ℂ)⁻¹) • coframe (-b)

theorem backward_apply (b v : ℂ) :
    backward b v = (det b : ℂ)⁻¹ * (v - b * conj v) := by
  change (det b : ℂ)⁻¹ * coframe (-b) v = _
  rw [coframe_apply,neg_mul,sub_eq_add_neg]

theorem forward_back {b : ℂ} (h : ‖b‖ < 1) (v : ℂ) :
    coframe b (backward b v) = v := by
  rw [coframe_apply,backward_apply,map_mul,map_inv₀,conj_ofReal,map_sub,map_mul,conj_conj]
  have hz : (det b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (det_pos h).ne'
  calc
    _ = (det b : ℂ)⁻¹ * ((det b : ℂ) * v) := by
      rw [show (det b : ℂ) = 1 - b * conj b by rw [det,ofReal_sub,ofReal_one,mul_conj]]
      ring
    _ = v := by rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]

theorem back_forward {b : ℂ} (h : ‖b‖ < 1) (v : ℂ) :
    backward b (coframe b v) = v := by
  rw [backward_apply,coframe_apply,map_add,map_mul,conj_conj]
  have hz : (det b : ℂ) ≠ 0 := ofReal_ne_zero.mpr (det_pos h).ne'
  calc
    _ = (det b : ℂ)⁻¹ * ((det b : ℂ) * v) := by
      rw [show (det b : ℂ) = 1 - b * conj b by rw [det,ofReal_sub,ofReal_one,mul_conj]]
      ring
    _ = v := by rw [← mul_assoc,inv_mul_cancel₀ hz,one_mul]

def structureAt (b : ℂ) : ℂ →L[ℝ] ℂ := (backward b).comp (I • coframe b)

theorem structure_apply (b v : ℂ) :
    structureAt b v = backward b (I * coframe b v) := rfl

theorem intertwines {b : ℂ} (h : ‖b‖ < 1) (v : ℂ) :
    coframe b (structureAt b v) = I * coframe b v :=
  forward_back h _

theorem square {b : ℂ} (h : ‖b‖ < 1) (v : ℂ) :
    structureAt b (structureAt b v) = -v := by
  rw [structure_apply,intertwines h,← mul_assoc,I_mul_I,neg_one_mul,map_neg,back_forward h]

theorem structure_zero (v : ℂ) : structureAt 0 v = I * v := by
  simp [structure_apply,backward_apply,coframe_apply,det]

theorem coframe_change (b c d : ℂ) (h : d * b = conj d * c) (v : ℂ) :
    coframe c (d * v) = d * coframe b v := by
  rw [coframe_apply,coframe_apply,map_mul,mul_add,← mul_assoc d b,h]
  ring

theorem structure_change (b c d : ℂ) (h : d * b = conj d * c)
    (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (v : ℂ) :
    structureAt c (d * v) = d * structureAt b v := by
  apply (Function.LeftInverse.injective (back_forward hc))
  rw [intertwines hc,coframe_change _ _ _ h,coframe_change _ _ _ h,intertwines hb]
  ring

theorem norm_change (m : BeltramiRep j) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    ‖m.v i (j.e i x)‖ = ‖m.v k (j.e k x)‖ := by
  have h := congrArg norm (m.law i k x hi hk)
  rw [norm_mul,norm_mul,norm_conj] at h
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (chartJacobian j i k x hi hk).2) h

def small (b : BeltramiRep j) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ‖b.v i z‖ < 1

/-- Transfer the compactness estimate to every coordinate, including
arbitrarily large atlases. -/
theorem small_near [CompactSpace X] (m : BeltramiRep j) :
    ∀ᶠ t : ℝ in 𝓝 0, small (scaleBeltrami ((t:ℂ) * higgsFactor) m) := by
  choose k hk using j.cover
  let f := fun x => ‖m.v (k x) (j.e (k x) x)‖
  have he (x : X) (i : ι) (hi : x ∈ (j.e i).source) : f x = ‖m.v i (j.e i x)‖ :=
    norm_change _ _ _ x (hk x) hi
  have hf : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    have hp := ((m.smooth (k x) _ ((j.e (k x)).map_source (hk x))).continuousAt.comp
      ((j.e (k x)).continuousAt (hk x))).norm
    apply hp.congr
    filter_upwards [(j.e (k x)).open_source.mem_nhds (hk x)] with y hy
    exact (he y _ hy).symm
  obtain ⟨r,hr⟩ := isCompact_range hf |>.bddAbove
  have hc : ContinuousAt (fun t : ℝ => ‖(t:ℂ) * higgsFactor‖ * r) 0 :=
    (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).norm.mul continuousAt_const
  filter_upwards [hc.eventually (gt_mem_nhds (by simp : ‖((0:ℝ):ℂ) * higgsFactor‖ * r < 1))]
    with t ht
  intro i z hz
  have hz' : ‖m.v i z‖ ≤ r := by
    have e : f ((j.e i).symm z) ≤ r := hr (Set.mem_range_self _)
    rwa [he _ i ((j.e i).map_target hz),(j.e i).right_inv hz] at e
  change ‖(t:ℂ) * higgsFactor * m.v i z‖ < 1
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)).trans_lt ht

theorem structure_speed (m v : ℂ) :
    HasDerivAt (fun t : ℝ => structureAt ((t:ℂ) * higgsFactor * m) v) (m * conj v) 0 := by
  let b := fun t : ℝ => (t:ℂ) * higgsFactor * m
  have hb : HasDerivAt b (higgsFactor * m) 0 := by
    simpa [b] using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const higgsFactor).mul_const m
  have hbc : HasDerivAt (fun t => conj (b t)) (conj (higgsFactor * m)) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hb
  have hd : HasDerivAt (fun t => (det (b t) : ℂ)) 0 0 := by
    have he : (fun t => (det (b t) : ℂ)) = fun t => 1 - b t * conj (b t) := by
      funext t
      rw [det,ofReal_sub,ofReal_one,mul_conj]
    rw [he]
    simpa [b] using (hb.mul hbc).const_sub 1
  have hu : HasDerivAt (fun t => I * coframe (b t) v) (I * (higgsFactor * m * conj v)) 0 :=
    ((hb.mul_const (conj v)).const_add v).const_mul I
  have hv := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hu
  have hr := (hd.inv (by simp [det,b])).mul (hu.sub (hb.mul hv))
  change HasDerivAt (fun t => structureAt (b t) v) _ _
  simp only [structure_apply,backward_apply]
  apply hr.congr_deriv
  simp [b,det,coframe_apply,higgsFactor]
  field_simp
  ring_nf
  simp

theorem det_smooth : ContDiff ℝ ∞ det := by
  have he : det = fun v : ℂ => 1 - (v.re * v.re + v.im * v.im) := by
    funext v
    rw [det,Complex.normSq_apply]
  rw [he]
  exact contDiff_const.sub ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))

theorem structure_smooth (b v : ℂ) (h : ‖b‖ < 1) :
    ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => structureAt w.1 w.2) (b,v) := by
  simp only [structure_apply,backward_apply,coframe_apply]
  have h₁ : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => I * (w.2 + w.1 * conj w.2)) (b,v) :=
    contDiffAt_const.mul (contDiffAt_snd.add (contDiffAt_fst.mul
      (Complex.conjCLE.contDiff.contDiffAt.comp _ contDiffAt_snd)))
  have h₂ : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (det w.1 : ℂ)) (b,v) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (det_smooth.contDiffAt.comp _ contDiffAt_fst)
  exact (h₂.inv (ofReal_ne_zero.mpr (det_pos h).ne')).mul (h₁.sub
    (contDiffAt_fst.mul (Complex.conjCLE.contDiff.contDiffAt.comp _ h₁)))

end BeltramiEnergy

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
