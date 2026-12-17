import ComplexFiberBundle.Geometry.Mabuchi.StripApproximationData
import ComplexFiberBundle.Geometry.KahlerFibrations.CscKRealCoordinates
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter Set Metric
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open ComplexFiberBundle.Geometry.Mabuchi.WeakGeodesic
open ComplexFiberBundle.Geometry.Mabuchi.MongeAmpere
open private secondChain from
  ComplexFiberBundle.Geometry.Mabuchi.LinearizedMongeAmpereSymmetry

namespace ComplexFiberBundle.Geometry.Mabuchi.BB

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {Ω : Forms n Y} {ψ : Y → ℝ}

private theorem spatial_add_hessian {u : StripPoint n → ℝ} {f : Coord n → ℝ}
    {p : StripPoint n} (hu : ContDiffAt ℝ ∞ u p) (hf : ContDiffAt ℝ ∞ f p.2)
    (d : StripPoint n) :
    fderiv ℝ (fderiv ℝ (fun q => u q + f q.2)) p d d =
      fderiv ℝ (fderiv ℝ u) p d d + fderiv ℝ (fderiv ℝ f) p.2 d.2 d.2 := by
  let A := ContinuousLinearMap.snd ℝ ℝ (Coord n)
  have hg : ContDiffAt ℝ ∞ (f ∘ A) p := hf.comp p A.contDiff.contDiffAt
  have he : fderiv ℝ (fun q => u q + f q.2) =ᶠ[𝓝 p]
      fderiv ℝ u + fderiv ℝ (f ∘ A) := by
    filter_upwards [(hu.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with x hu' hg'
    exact fderiv_add (hu'.differentiableAt (by simp)) (hg'.differentiableAt (by simp))
  rw [he.fderiv_eq,
    fderiv_add ((hu.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp))
      ((hg.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)),
    add_apply,add_apply,secondChain f A p hf A.contDiff.contDiffAt]
  have ea : fderiv ℝ A = fun _ => A := funext fun _ => A.hasFDerivAt.fderiv
  rw [ea,fderiv_fun_const]
  change _ + (fderiv ℝ f p.2 0 + fderiv ℝ (fderiv ℝ f) p.2 d.2 d.2) = _
  rw [map_zero,zero_add]

/-- Removing the background form by adding a spatial potential. -/
theorem mixedValue_potential {u : StripPoint n → ℝ} {f : Coord n → ℝ} {p : StripPoint n}
    (hu : ContDiffAt ℝ ∞ u p) (hf : ContDiffAt ℝ ∞ f p.2)
    (a b : ℝ) (w : Coord n) :
    mixedValue 0 (fun q => u q + f q.2) p a b w = mixedValue (curv f) u p a b w := by
  unfold mixedValue
  rw [spatial_add_hessian hu hf,spatial_add_hessian hu hf,curv_apply,smul_smul,
    Complex.I_mul_I,neg_one_smul,map_neg]
  simp only [Pi.zero_apply,zero_apply]
  ring

/-- A strip approximation and a smooth local potential for Ω give
uniformly close smooth plurisubharmonic weights on each compact patch. -/
theorem uniform_psh {U : ℝ → Y → ℝ} {V : ℕ → ℝ → Y → ℝ}
    (hs : StripApproximation Ω U V) (c : Patch n Y) (K : Set (Coord n))
    (hK : IsCompact K) (hsub : K ⊆ c.dom) (hψ : SmoothPotential (n:=n) ψ)
    (hcurv : ∀ x ∈ K, curv (ψ ∘ c.param) x = Ω c x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : StripPoint n → ℝ, ∀ p ∈ Icc (0:ℝ) 1 ×ˢ K, ContDiffAt ℝ ∞ H p ∧
      |H p - (localPath c U p + ψ (c.param p.2))| ≤ ε ∧ ∀ a b w, 0 ≤ mixedValue 0 H p a b w := by
  obtain ⟨j,hj⟩ := (Metric.tendstoUniformlyOn_iff.mp
    (hs.compact c K hK hsub).value ε hε).exists
  refine ⟨fun q => localPath c (V j) q + (ψ ∘ c.param) q.2,?_⟩
  intro p hp
  have hz := hsub hp.2
  have hu := hs.smooth j c p ⟨hp.1,hz⟩
  have hf := (hψ.2 c).contDiffAt (c.openDom.mem_nhds hz)
  refine ⟨hu.add (hf.comp p (f:=Prod.snd) contDiffAt_snd),?_,?_⟩
  · have he := hj p hp
    rw [dist_comm,Real.dist_eq] at he
    simpa only [Function.comp_apply,add_sub_add_right_eq_sub] using he.le
  · intro a b w
    rw [mixedValue_potential hu hf]
    unfold mixedValue
    rw [hcurv p.2 hp.2]
    exact (hs.strict j c p ⟨hp.1,hz⟩).mixed a b w

end ComplexFiberBundle.Geometry.Mabuchi.BB
end
