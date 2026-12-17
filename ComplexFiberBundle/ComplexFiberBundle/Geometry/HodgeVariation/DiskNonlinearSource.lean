import ComplexFiberBundle.Geometry.HodgeVariation.DiskVectorCauchy
import ComplexFiberBundle.Geometry.HodgeVariation.Superposition
import ComplexFiberBundle.Geometry.HodgeVariation.SmoothSmallSolutions

noncomputable section
open Filter Topology Set Metric MeasureTheory
open scoped ContDiff Convolution
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.CauchyTransform
open ComplexFiberBundle.Geometry.PeriodMaps.CechEstimate
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
open LocalDolbeault

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


variable {d : ℕ}

private def insertArgs : Params (Maps d) →L[ℝ] C(↥Disk,Params (ℂ × Vec d)) where
  toFun v := ⟨fun z => (v.1,0,v.2 z), continuous_const.prodMk
    (continuous_const.prodMk v.2.continuous)⟩
  map_add' := by intro a b; ext z <;> simp
  map_smul' := by intro r a; ext z <;> simp
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : Params (Maps d) × ↥Disk => (x.1.1,(0:ℂ),x.1.2 x.2))
    fun_prop

/-- Smooth parameter dependence on the closed unit disk. The source
is centered at (p,y), rescaled by r², and translated by t. -/
theorem diskSource (F : ℂ × Vec d → Vec d) (p : ℂ) (y : Vec d)
    (h : ∀ᶠ z in 𝓝 (p,y), ContDiffAt ℝ ∞ F z) :
    ∃ Q : Params (Maps d) → Maps d,
      ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ Q x ∧ ∀ z : ↥Disk,
        Q x z = smallCut (z.val + x.1.2) •
          F (p + x.1.1^2 • (z.val + x.1.2), y + x.2 z) := by
  let Ω := interior {z | ContDiffAt ℝ ∞ F z}
  have hp : (p,y) ∈ Ω := mem_interior_iff_mem_nhds.mpr h
  let J := fun a : Params (ℂ × Vec d) => (p + a.1.1^2 • (a.2.1+a.1.2), y + a.2.2)
  let Φ := fun a : Params (ℂ × Vec d) => smallCut (a.2.1+a.1.2) • F (J a)
  have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
  have ho : IsOpen (J ⁻¹' Ω) := isOpen_interior.preimage hJ.continuous
  have hs : ContDiffOn ℝ ∞ Φ (J ⁻¹' Ω) := by
    intro a ha
    have hF : ContDiffAt ℝ ∞ F (J a) := interior_subset (show J a ∈ Ω from ha)
    have hc : ContDiffAt ℝ ∞ (fun a : Params (ℂ × Vec d) => smallCut (a.2.1+a.1.2)) a :=
      (show ContDiff ℝ ∞ smallCut from smallCut.contDiff).contDiffAt.comp a
        (show ContDiffAt ℝ ∞ (fun a : Params (ℂ × Vec d) => a.2.1+a.1.2) a by fun_prop)
    exact (hc.smul (hF.comp a hJ.contDiffAt)).contDiffWithinAt
  let j : C(↥Disk,Params (ℂ × Vec d)) :=
    ⟨fun z => (0,z.val,0),continuous_const.prodMk
      (continuous_subtype_val.prodMk continuous_const)⟩
  let P := fun x : Params (Maps d) => j + insertArgs x
  have hP : ContDiff ℝ ∞ P := contDiff_const.add insertArgs.contDiff
  have e (x : Params (Maps d)) (z : ↥Disk) : P x z = (x.1,z.val,x.2 z) := by
    change ((0:ℝ × ℂ),z.val,(0:Vec d)) + (x.1,(0:ℂ),x.2 z) = _
    simp
  have hP₀ : ∀ z : ↥Disk, P 0 z ∈ J ⁻¹' Ω := by
    intro z
    rw [e,mem_preimage]
    simpa only [J,Prod.fst_zero,Prod.snd_zero,zero_pow (by decide : 2 ≠ 0),
      zero_smul,add_zero,ContinuousMap.zero_apply] using hp
  obtain ⟨T,hT⟩ := superposition (K := ↥Disk) ho hs
  refine ⟨T ∘ P,?_⟩
  filter_upwards [hP.continuous.continuousAt.eventually
    ((superposition_open (K := ↥Disk) ho).eventually_mem hP₀)] with x hx
  have ht := hT (P x) hx
  refine ⟨ht.1.comp x hP.contDiffAt,?_⟩
  intro z
  rw [Function.comp_apply,ht.2.self_of_nhds,e]

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix
end
