import ComplexFiberBundle.Geometry.KahlerFibrations.ManifoldCorrection
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace ProductCorrection

variable {B P F : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

open ComplexFiberBundle.Geometry.HiggsBundles.PrincipalForms (preferred)
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open private chooseTests from ComplexFiberBundle.Geometry.KahlerFibrations.CompactActionVelocities

variable {N Y : Type} [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

/-- Solve a common system of CR defects. Only the finitely many
measurements selected by the proof need to stay in fixed target charts. -/
theorem normalizeMaps {H : Y → B × P → N} {b : B}
    (hs : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ y, ContMDiffAt 𝓘(ℝ,B × P) 𝓘(ℝ,F) ∞ (H y) z ∧
      MDifferentiableAt 𝓘(ℂ,P) 𝓘(ℂ,F) (fun p => H y (z.1,p)) z.2)
    (hsep : ∀ w, (∀ y, dParam F (H y) (b,0) w = 0) → w = 0)
    (hd : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ v, ∃ w, ∀ y,
      dBase F (H y) z (Complex.I • v) - Complex.I • dBase F (H y) z v =
        dParam F (H y) z w) :
    ∃ u : B → P, u b = 0 ∧ ∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ u s ∧
      ∀ y, MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,F) (fun t => H y (t,u t)) s := by
  let : FiniteDimensional ℝ P := FiniteDimensional.trans ℝ ℂ P
  let : IsManifold 𝓘(ℝ,F) ∞ N := Submersion.underlyingRealManifold
  let I := Y × (F →L[ℝ] ℝ)
  let D : I → Module.Dual ℝ P :=
    fun i => (i.2.comp (dParam F (H i.1) (b,0))).toLinearMap
  have sep (w) (hw : ∀ i, D i w = 0) : w = 0 := by
    apply hsep
    intro y
    obtain ⟨f,_,hf⟩ := exists_dual_vector'' ℝ (dParam F (H y) (b,0) w)
    exact norm_eq_zero.mp (hf.symm.trans (hw (y,f)))
  obtain ⟨m,t,ht⟩ := chooseTests (Module.finrank ℝ P) P le_rfl D sep
  let c := fun i => (t i).1
  let a := fun i => chartAt F (H (c i) (b,0))
  let K : B × P → (Fin m → F) := fun z i => a i (H (c i) z)
  have inside : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ i, H (c i) z ∈ (a i).source := by
    apply eventually_all.mpr
    intro i
    exact (hs.self_of_nhds (c i)).1.continuousAt.tendsto
      ((a i).open_source.mem_nhds (mem_chart_source _ _))
  have sm : ∀ᶠ z in 𝓝 (b,(0:P)), ContDiffAt ℝ ∞ K z := by
    filter_upwards [hs,inside] with z hz ha
    apply contDiffAt_pi.mpr
    intro i
    have h : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (a i) (a i).source := contMDiffOn_chart
    exact contMDiffAt_iff_contDiffAt.mp ((h.contMDiffAt
      ((a i).open_source.mem_nhds (ha i))).comp z (hz (c i)).1)
  have der (z : B × P) (hz : ContDiffAt ℝ ∞ K z) (i) (v) :
      fderiv ℝ K z v i = fderiv ℝ ((a i) ∘ H (c i)) z v := by
    let r : (Fin m → F) →L[ℝ] F := ContinuousLinearMap.proj i
    have e : fderiv ℝ ((a i) ∘ H (c i)) z = r.comp (fderiv ℝ K z) :=
      (r.hasFDerivAt.comp z (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [e]
    rfl
  have inj : Function.Injective (vertical K (b,0)) := by
    have e (i) (w) : vertical K (b,0) w i = dParam F (H (c i)) (b,0) w := by
      have h := (hs.self_of_nhds (c i)).1.mdifferentiableAt (by simp)
      have d : HasFDerivAt ((a i) ∘ H (c i)) (tangentD ℝ (B × P) F (H (c i)) (b,0)) (b,0) :=
        preferred h.hasMFDerivAt
      change fderiv ℝ K (b,0) (0,w) i = _
      rw [der _ sm.self_of_nhds,d.fderiv,dParam_eq h]
    intro v w hv
    apply ht.1
    funext i
    change (t i).2 (dParam F (H (c i)) (b,0) v) = (t i).2 (dParam F (H (c i)) (b,0) w)
    rw [← e,← e,hv]
  let L := fun z i => tangentD ℝ F F (a i) (H (c i) z)
  have rel : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ i,
      (∀ v, L z i (Complex.I • v) = Complex.I • L z i v) ∧
      (∀ v, fderiv ℝ K z (v,0) i = L z i (dBase F (H (c i)) z v)) ∧
      (∀ w, vertical K z w i = L z i (dParam F (H (c i)) z w)) := by
    filter_upwards [hs,inside,sm] with z hz ha hk i
    have h : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (a i) (a i).source := contMDiffOn_chart
    have r := realTangent ((h.contMDiffAt
      ((a i).open_source.mem_nhds (ha i))).mdifferentiableAt (by simp))
    have d := (hz (c i)).1.mdifferentiableAt (by simp)
    have e (v) : fderiv ℝ K z v i = L z i (tangentD ℝ (B × P) F (H (c i)) z v) := by
      rw [der z hk,← vectorD]
      exact (Axes.chain r.1 d v).symm
    exact ⟨r.2,fun v => by rw [dBase_eq d]; exact e (v,0),
      fun w => by rw [dParam_eq d]; exact e (0,w)⟩
  have vc : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ w, vertical K z (Complex.I • w) = Complex.I • vertical K z w := by
    filter_upwards [hs,rel] with z hz he w
    funext i
    have ep (v) : dParam F (H (c i)) z (Complex.I • v) = Complex.I • dParam F (H (c i)) z v :=
      (realTangent (hz (c i)).2).2 v
    rw [Pi.smul_apply,(he i).2.2,(he i).2.2,ep,(he i).1]
  obtain ⟨u,ub,hu⟩ := normalize sm vc inj
  have lim : Tendsto (fun s => (s,u s)) (𝓝 b) (𝓝 (b,0)) := by
    have c' : ContinuousAt (fun s => (s,u s)) b :=
      continuousAt_id.prodMk hu.self_of_nhds.1.continuousAt
    simpa only [ub] using c'.tendsto
  refine ⟨u,ub,?_⟩
  filter_upwards [hu, lim.eventually hs, lim.eventually hd, lim.eventually rel] with s h h' d e
  refine ⟨h.1,fun y => graphHol ((h' y).1.mdifferentiableAt (by simp)) (h' y).2
    (h.1.differentiableAt (by simp)) ?_⟩
  intro v
  obtain ⟨w,hw⟩ := d v
  have hh : horizontal K (s,u s) v = vertical K (s,u s) w := by
    funext i
    unfold horizontal
    rw [Pi.sub_apply,Pi.smul_apply,(e i).2.1,(e i).2.1,(e i).2.2,← (e i).1,← map_sub,hw]
  rw [hw y,← map_add,h.2 v w hh,map_zero]

end ProductCorrection
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
