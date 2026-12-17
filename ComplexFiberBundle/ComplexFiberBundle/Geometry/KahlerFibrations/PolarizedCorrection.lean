import ComplexFiberBundle.Geometry.HolomorphicConnections.NormalizedFamily

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


namespace ProductCorrection

variable {B P F : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- The antiholomorphic part of a real differential, with the conventional
factor suppressed. -/
def defect (u : B → P) (s v : B) : P :=
  fderiv ℝ u s (Complex.I • v) - Complex.I • fderiv ℝ u s v

def horizontal (H : B × P → F) (z : B × P) (v : B) : F :=
  fderiv ℝ H z (Complex.I • v,0) - Complex.I • fderiv ℝ H z (v,0)

def vertical (H : B × P → F) (z : B × P) : P →L[ℝ] F :=
  (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ B P)

private theorem horizontal_solution {H : B × P → P} {b : B}
    (hs : ∀ᶠ z in 𝓝 (b,(0:P)), ContDiffAt ℝ ∞ H z)
    (hc : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ w, vertical H z (Complex.I • w) = Complex.I • vertical H z w)
    (hd : ∀ w, vertical H (b,0) w = w) :
    ∃ u : B → P, u b = 0 ∧ ∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ u s ∧
      ∀ v w, horizontal H (s,u s) v = vertical H (s,u s) w →
        w + defect u s v = 0 := by
  let : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let : CompleteSpace P := FiniteDimensional.completeSpace ℂ P
  have hi : ∀ᶠ z in 𝓝 (b,(0:P)), Function.Injective (vertical H z) := by
    have h : vertical H (b,0) = 1 := ContinuousLinearMap.ext hd
    have c : ContinuousAt (vertical H) (b,0) :=
      (hs.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp continuousAt_const
    have d : IsUnit (vertical H (b,0)) := h.symm ▸ isUnit_one
    filter_upwards [c.tendsto.eventually (Units.isOpen.eventually_mem d)] with z hz
    obtain ⟨e,he⟩ := hz
    rw [← he]
    exact (ContinuousLinearEquiv.ofUnit e).injective
  obtain ⟨u,hb,hu⟩ := ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.solveTests hs hd
  let J := fun s => (s,u s)
  have lim : Tendsto J (𝓝 b) (𝓝 (b,0)) := by
    have c : ContinuousAt J b := continuousAt_id.prodMk hu.self_of_nhds.1.continuousAt
    simpa only [J,hb] using c.tendsto
  refine ⟨u,hb,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hu,lim.eventually hi,lim.eventually hs,
    lim.eventually hc] with s hu' hi' hs' hc'
  refine ⟨hu'.self_of_nhds.1,?_⟩
  have he : H ∘ J =ᶠ[𝓝 s] fun _ => H (b,0) := hu'.mono fun _ hx => hx.2
  have hJ : HasFDerivAt J ((ContinuousLinearMap.id ℝ B).prod (fderiv ℝ u s)) s :=
    (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hu'.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
  have hz := ((hs'.differentiableAt (by simp)).hasFDerivAt.comp s hJ).fderiv
  rw [he.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (H (b,0)) s).fderiv] at hz
  have z (v : B) : fderiv ℝ H (s,u s) (v,0) + vertical H (s,u s) (fderiv ℝ u s v) = 0 := by
    change _ + fderiv ℝ H (s,u s) (0,fderiv ℝ u s v) = 0
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
    exact (congrArg (fun l : B →L[ℝ] P => l v) hz).symm
  intro v w hw
  change Function.Injective (vertical H (s,u s)) at hi'
  change ∀ w, vertical H (s,u s) (Complex.I • w) = Complex.I • vertical H (s,u s) w at hc'
  apply hi'
  rw [map_zero,map_add,← hw,defect,map_sub,hc']
  unfold horizontal
  rw [sub_add_sub_comm, ← smul_add,z,z,smul_zero,sub_zero]

/-- A finite list of smooth measurements need only detect all vertical
directions at the center. Their values may live in a larger space. -/
theorem normalize {H : B × P → F} {b : B}
    (hs : ∀ᶠ z in 𝓝 (b,(0:P)), ContDiffAt ℝ ∞ H z)
    (hc : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ w, vertical H z (Complex.I • w) = Complex.I • vertical H z w)
    (hd : Function.Injective (vertical H (b,0))) :
    ∃ u : B → P, u b = 0 ∧ ∀ᶠ s in 𝓝 b, ContDiffAt ℝ ∞ u s ∧
      ∀ v w, horizontal H (s,u s) v = vertical H (s,u s) w →
        w + defect u s v = 0 := by
  let D := vertical H (b,0)
  let d : P →ₗ[ℂ] F :=
    { toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z w
        have h := hc.self_of_nhds w
        change D (Complex.I • w) = Complex.I • D w at h
        change D (z • w) = z • D w
        have eq (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V) :
            z • x = z.re • x + z.im • (Complex.I • x) := by
          conv_lhs => rw [← Complex.re_add_im z]
          rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
        rw [eq,eq _ (D w),map_add,map_smul,map_smul,h] }
  obtain ⟨q,hq⟩ := d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hd)
  let p := q.toContinuousLinearMap
  let K := p ∘ H
  have hp : ContDiff ℝ ∞ p := p.restrictScalars ℝ |>.contDiff
  have hk : ∀ᶠ z in 𝓝 (b,(0:P)), ContDiffAt ℝ ∞ K z :=
    hs.mono fun z h => hp.contDiffAt.comp z h
  have he (z : B × P) (hz : ContDiffAt ℝ ∞ H z) (w : B × P) :
      fderiv ℝ K z w = p (fderiv ℝ H z w) := by
    have h := ((p.restrictScalars ℝ).hasFDerivAt.comp z
      (hz.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact congrArg (fun l : B × P →L[ℝ] P => l w) h
  have hv (z : B × P) (hz : ContDiffAt ℝ ∞ H z) (w : P) :
      vertical K z w = p (vertical H z w) := he z hz (0,w)
  have hkc : ∀ᶠ z in 𝓝 (b,(0:P)), ∀ w, vertical K z (Complex.I • w) = Complex.I • vertical K z w := by
    filter_upwards [hs,hc] with z hz hz' w
    rw [hv z hz,hv z hz,hz',map_smul]
  have hkd (w) : vertical K (b,0) w = w := by
    rw [hv _ hs.self_of_nhds]
    exact LinearMap.congr_fun hq w
  obtain ⟨u,hb,hu⟩ := horizontal_solution hk hkc hkd
  have lim : Tendsto (fun s => (s,u s)) (𝓝 b) (𝓝 (b,0)) := by
    have c : ContinuousAt (fun s => (s,u s)) b :=
      continuousAt_id.prodMk hu.self_of_nhds.1.continuousAt
    simpa only [hb] using c.tendsto
  refine ⟨u,hb,?_⟩
  filter_upwards [hu,lim.eventually hs] with s h h'
  refine ⟨h.1,fun v w hw => h.2 v w ?_⟩
  rw [hv _ h',← hw,horizontal,horizontal,he _ h',he _ h',map_sub,map_smul]

end ProductCorrection
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
