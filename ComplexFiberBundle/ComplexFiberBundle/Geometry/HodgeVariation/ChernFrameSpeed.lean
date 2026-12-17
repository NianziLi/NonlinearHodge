import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalPrincipalAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeReading
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeHiggsHorizontal

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η α Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) α} {H : Charts G Z η} {e : η}
    {j : CurveAtlas S κ} {u : FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

open ProductChart

/-- Read a tangent vector in principal frame coordinates. The same real
linear map computes both components, commutes with the complex structure,
and evaluates the original Higgs form in the compactly translated frame. -/
theorem frame_speed (U : FramedAtlas A j H u) (pr : Principal A D H)
    (hg : ComplexSemisimple H e) (hu : fixedPair A H e F u)
    (hj : CurveCompatible j D) {i : κ} {z : ℂ} (hz : z ∈ (j.e i).target)
    {g : G} {k : η} (hk : g ∈ (H.c k).source) {l : ι}
    (hl : A.R g (U.σ i z) ∈ (A.c l).source) :
    let p := A.R g (U.σ i z)
    ∃ T : E →L[ℝ] ℂ × Z,
      (∀ γ : ℝ → P, ∀ w : E, Velocity A l p γ w →
        HasDerivAt (fun t => j.e i (A.π (γ t))) (T w).1 0 ∧
        HasDerivAt (fun t => H.c k (U.ratio pr i (γ t))) (T w).2 0) ∧
      ∀ w : E, T (u.J l (A.c l p) w) = Complex.I • (T w) ∧
        u.Φ l (A.c l p) w = (T w).1 • adjointAt H e g⁻¹ (U.φ i z) := by
  intro p
  let C := U.principalChart pr i k 1
  let q := (z,H.c k g)
  have hq : q ∈ C.target := ⟨hz,(H.c k).map_source hk⟩
  have hp : C.symm q = p := by
    change A.R ((H.c k).symm (H.c k g) * 1) (U.σ i z) = _
    rw [(H.c k).left_inv hk,mul_one]
  have hpc : p ∈ C.source := hp ▸ C.map_target hq
  have he : C p = q := hp ▸ C.right_inv hq
  let f := C ∘ (A.c l).symm
  let b := A.c l ∘ C.symm
  have hf : DifferentiableAt ℝ f (A.c l p) :=
    ((U.compatible pr hg hu hj).forward (i,k,1) l p hl hpc).differentiableAt (by simp)
  have heq : b = frameMap A H l k (U.σ i) := by
    funext y
    change A.c l (A.R ((H.c k).symm y.2 * 1) (U.σ i y.1)) = _
    rw [mul_one]
    rfl
  have hb : DifferentiableAt ℝ b q := by
    rw [heq]
    exact (frameMap_tensors pr hg hu (U.frame i z hz) hk hl).1
  have hbq : b q = A.c l p := by rw [show b q = A.c l (C.symm q) from rfl,hp]
  have hfp : f (A.c l p) = q := by
    change C ((A.c l).symm (A.c l p)) = q
    rw [(A.c l).left_inv hl,he]
  let T := fderiv ℝ f (A.c l p)
  let R := fderiv ℝ b q
  have hid (w : E) : R (T w) = w := by
    have hh : HasFDerivAt b R (f (A.c l p)) := hfp.symm ▸ hb.hasFDerivAt
    have ht : b ∘ f =ᶠ[𝓝 (A.c l p)] id := by
      filter_upwards [((A.c l).symm.continuousAt ((A.c l).map_source hl)).eventually
        (C.open_source.eventually_mem (by rw [(A.c l).left_inv hl]; exact hpc)),
        (A.c l).open_target.eventually_mem ((A.c l).map_source hl)] with y hy hy'
      simp only [Function.comp_apply,b,f,C.left_inv hy,(A.c l).right_inv hy',id_eq]
    exact DFunLike.congr_fun ((hh.comp _ hf.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq ht)) w
  have hrev (w : ℂ × Z) : T (R w) = w := by
    have hh : HasFDerivAt f T (b q) := hbq.symm ▸ hf.hasFDerivAt
    have ht : f ∘ b =ᶠ[𝓝 q] id := by
      filter_upwards [(C.symm.continuousAt hq).eventually
        ((A.c l).open_source.eventually_mem (by rw [hp]; exact hl)),
        C.open_target.eventually_mem hq] with y hy hy'
      simp only [Function.comp_apply,b,f,(A.c l).left_inv hy,C.right_inv hy',id_eq]
    exact DFunLike.congr_fun ((hh.comp _ hb.hasFDerivAt).unique
      ((hasFDerivAt_id _).congr_of_eventuallyEq ht)) w
  refine ⟨T,?_,?_⟩
  · intro γ w hw
    have hd : HasFDerivAt f T ((A.c l ∘ γ) 0) := by
      rw [Function.comp_apply,hw.1]
      exact hf.hasFDerivAt
    have hv : HasDerivAt (fun t => (j.e i (A.π (γ t)),H.c k (U.ratio pr i (γ t)))) (T w) 0 := by
      apply (hd.comp_hasDerivAt (0:ℝ) hw.2.2).congr_of_eventuallyEq
      filter_upwards [hw.2.1.eventually ((A.c l).open_source.eventually_mem
        (show γ 0 ∈ (A.c l).source by rw [hw.1]; exact hl))] with t ht
      change (_,_) = U.frameCoords pr i k 1 ((A.c l).symm (A.c l (γ t)))
      simp only [frameCoords,(A.c l).left_inv ht,inv_one,mul_one]
    exact ⟨(ContinuousLinearMap.fst ℝ ℂ Z).hasFDerivAt.comp_hasDerivAt (0:ℝ) hv,
      (ContinuousLinearMap.snd ℝ ℂ Z).hasFDerivAt.comp_hasDerivAt (0:ℝ) hv⟩
  · intro w
    have ht : R (Complex.I • T w) = u.J l (A.c l p) (R (T w)) ∧
        u.Φ l (A.c l p) (R (T w)) = (T w).1 • adjointAt H e g⁻¹ (U.φ i z) := by
      unfold R
      rw [heq]
      exact (frameMap_tensors pr hg hu (U.frame i z hz) hk hl).2 (T w)
    rw [hid] at ht
    exact ⟨(congrArg T ht.1.symm).trans (hrev _),ht.2⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
