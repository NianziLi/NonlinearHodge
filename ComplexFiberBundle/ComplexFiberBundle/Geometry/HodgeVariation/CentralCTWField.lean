import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCTWFields
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedVerticalReading
import ComplexFiberBundle.Geometry.HodgeVariation.FamilyTypeFrames

noncomputable section
open Complex Filter
open scoped ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.Energy
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
open BeltramiEnergy Set Dirichlet Dirichlet.Parametric
open ProductVariation


open OrbitDefect OrbitDefect.Marked OrbitDefect.BundleTypes

variable {X Y ι κ η G Z D V U : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Group G] [TopologicalSpace G] {j : CurveAtlas X ι}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {H : Charts G Z η} {e : η} {A : Atlas Y D X G κ}
    {u₀ : FixedTensor κ D Z} {W : FramedAtlas A j H u₀}

omit [FiniteDimensional ℂ Z] [CompleteSpace V] in
private theorem frame_form_change
    {u : FixedTensor κ D Z} (h : fixedPair A H e V u)
    {i : ι} {z : ℂ} (hz : z ∈ (j.e i).target) {k l : κ}
    (hk : W.σ i z ∈ (A.c k).source) (hl : W.σ i z ∈ (A.c l).source) (d : ℂ) :
    u.Φ l (A.c l (W.σ i z)) (fderiv ℝ (A.c l ∘ W.σ i) z d) =
      u.Φ k (A.c k (W.σ i z)) (fderiv ℝ (A.c k ∘ W.σ i) z d) := by
  let y := (A.c l) (W.σ i z)
  let f := (A.c k) ∘ (A.c l).symm
  let a := A.c l ∘ W.σ i
  have hy : y ∈ (A.c l).target := (A.c l).map_source hl
  have hk' : (A.c l).symm y ∈ (A.c k).source := by
    rw [show (A.c l).symm y = W.σ i z from (A.c l).left_inv hl]
    exact hk
  have he : A.c k ∘ W.σ i =ᶠ[𝓝 z] f ∘ a := by
    filter_upwards [(W.frame i z hz).1.2.2.1.eventually ((A.c l).open_source.eventually_mem hl)]
      with w hw
    simp only [f,a,Function.comp_apply,(A.c l).left_inv hw]
  have df : DifferentiableAt ℝ f (a z) := (A.change l k y hy hk').differentiableAt (by simp)
  have da : DifferentiableAt ℝ a z := ((W.frame i z hz).1.2.2.2 l hl).1
  have ho : u.Φ l y (fderiv ℝ a z d) =
      u.Φ k (f y) (fderiv ℝ f y (fderiv ℝ a z d)) :=
    h.1.formOverlap 0 (mem_univ _) l k y hy hk' _
  rw [he.fderiv_eq,fderiv_comp z df da,ContinuousLinearMap.comp_apply]
  rw [show f y = A.c k (W.σ i z) by
    simp only [f,y,Function.comp_apply,(A.c l).left_inv hl]] at ho
  exact ho

/-- Evaluate the actual family of Higgs forms in the fixed central
frame. Frame changes need only preserve the forms pointwise. -/
theorem central_form_regular (h₀ : fixedPair A H e V u₀)
    {u : U → FixedTensor κ D Z} (hu : ∀ᶠ y in 𝓝 0, fixedPair A H e V (u y))
    {form : ι → U × ℂ × ℂ → Z} (h : CentralForm W u form)
    (hs : ∀ k p, p ∈ (A.c k).target →
      ContDiffAt ℝ 2 (fun q : U × D => (u q.1).Φ k q.2) (0,p)) :
    ∀ i z, z ∈ (j.e i).target → ∀ l : Z →ₗ[ℂ] ℂ,
      ContDiffAt ℝ 2 (fun p => l (form i p)) (0,z,1) := by
  intro i z hz l
  obtain ⟨k,hk⟩ := A.cover (W.σ i z)
  let a := A.c k ∘ W.σ i
  let x : U × ℂ × ℂ := (0,z,1)
  have hr : ContDiffAt ℝ ∞ a z := by
    refine inFrame_smooth (u:=u₀) (c:=j.e i) ?_ h₀ hk
    filter_upwards [(j.e i).open_target.eventually_mem hz] with y hy
    exact ⟨_,(W.frame i y hy).1⟩
  have hd : ContDiffAt ℝ 2 (fderiv ℝ a) z := hr.fderiv_right (by simp)
  have h₁ : ContDiffAt ℝ 2 (fun p : U × ℂ × ℂ => (u p.1).Φ k (a p.2.1)) x :=
    (hs k _ ((A.c k).map_source hk)).comp x (f := fun p => (p.1,a p.2.1))
      (contDiffAt_fst.prodMk ((hr.of_le (by simp)).comp x contDiffAt_snd.fst))
  have h₂ : ContDiffAt ℝ 2 (fun p : U × ℂ × ℂ => fderiv ℝ a p.2.1 p.2.2) x :=
    (hd.comp x (f:=fun p => p.2.1) contDiffAt_snd.fst).clm_apply contDiffAt_snd.snd
  have hl : ContDiff ℝ 2 l := l.toContinuousLinearMap.contDiff.restrict_scalars ℝ
  apply (hl.contDiffAt.comp x (h₁.clm_apply h₂)).congr_of_eventuallyEq
  have hc : ContinuousAt (fun p : U × ℂ × ℂ => (p.1,p.2.1)) x :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  have hq : ContinuousAt (fun p : U × ℂ × ℂ => p.2.1) x := continuousAt_snd.fst
  have hp : ContinuousAt (Prod.fst : U × ℂ × ℂ → U) x := continuousAt_fst
  filter_upwards [hc.eventually (h i z hz),hp.eventually hu,
    hq.eventually ((j.e i).open_target.eventually_mem hz),
    hq.eventually ((W.frame i z hz).1.2.2.1.eventually ((A.c k).open_source.eventually_mem hk))]
    with p hp' hu' hz' hk'
  obtain ⟨k',hk'',he⟩ := hp' p.2.2
  exact congrArg l (he.trans (frame_form_change (W:=W) hu' hz' hk' hk'' p.2.2))

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
