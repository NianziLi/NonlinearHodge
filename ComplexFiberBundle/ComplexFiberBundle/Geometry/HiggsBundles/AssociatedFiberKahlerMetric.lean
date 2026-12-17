import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFieldData

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.Definition55
open Set Filter
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S Y : ComplexManifold.{0}}

/-- Agreement of the real and complex differentials in these model spaces. -/
private theorem underlyingTangent {B T P N : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup T] [NormedSpace ℂ T]
    [TopologicalSpace P] [ChartedSpace B P]
    [TopologicalSpace N] [ChartedSpace T N]
    {f : P → N} {x : P} (h : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,T) f x) (u : B) :
    tangentD ℝ B T f x u = tangentD ℂ B T f x u := by
  have hr : HasMFDerivAt 𝓘(ℝ,B) 𝓘(ℝ,T) f x ((tangentD ℂ B T f x).restrictScalars ℝ) :=
    ⟨h.hasMFDerivAt.1,h.hasMFDerivAt.2.restrictScalars ℝ⟩
  exact congrArg (fun d : B →L[ℝ] T => d u) hr.mfderiv

private theorem imageOfChartVector (Y : ComplexManifold.{0})
    (e : Y.carrier ≃ Y.carrier)
    (he : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e)
    (hi : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e.symm)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target) (u : Y.model) :
    tangentD ℂ Y.model Y.model e (fiberPoint Y Y e p z) (toFiber Y Y e p z u) =
      tangentD ℂ Y.model Y.model (chartAt Y.model p).symm z u := by
  let c := chartAt Y.model p
  let φ := fiberPoint Y Y e p
  have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c.symm z :=
    ((show ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) 1 c.symm c.target from
      contMDiffOn_chart_symm).mdifferentiableOn (by simp)).mdifferentiableAt
      (c.open_target.mem_nhds hz)
  have hφ : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ z := (hi _).comp z hc
  have eq : e ∘ φ = c.symm := funext fun w => e.apply_symm_apply _
  change tangentD ℂ Y.model Y.model e (φ z) (tangentD ℝ Y.model Y.model φ z u) = _
  rw [underlyingTangent hφ]
  have h := (he (φ z)).hasMFDerivAt.comp z hφ.hasMFDerivAt
  have hh : tangentD ℂ Y.model Y.model (e ∘ φ) z u =
      tangentD ℂ Y.model Y.model e (φ z) (tangentD ℂ Y.model Y.model φ z u) :=
    congrArg (fun d : Y.model →L[ℂ] Y.model => d u) h.mfderiv
  rw [eq] at hh
  exact hh.symm

/-- In a unitary frame the pulled-back tensor coefficients are independent
of the base. No regularity of the pointwise choice of a global frame enters. -/
theorem unitaryCoordinates (S Y : ComplexManifold.{0}) (U : Set S.carrier)
    (e : S.carrier → Y.carrier ≃ Y.carrier)
    (he : ∀ s ∈ U, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e s))
    (hinv : ∀ s ∈ U, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e s).symm)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (hi : ∀ s ∈ U, ∀ (y : Y.carrier) (u v : Y.model),
      let d := tangentD ℂ Y.model Y.model (e s) y
      w.eval (e s y,d u,d v) = w.eval (y,u,v))
    (p : Y.carrier) (a b : Y.model) :
    SmoothCoordinate S Y U p (E := ℂ) (fun s _ z =>
      w.eval (fiberPoint Y Y (e s) p z,toFiber Y Y (e s) p z a,toFiber Y Y (e s) p z b)) := by
  let c := chartAt Y.model p
  let k := SuspendedMetric.coefficient Y w c.symm a b
  refine ⟨fun q => k q.2,?_,?_⟩
  · have hφ : MDifferentiableOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c.symm c.target :=
      (show ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) 1 c.symm c.target from
        contMDiffOn_chart_symm).mdifferentiableOn (by simp)
    have hk := hw.smooth c.open_target c.symm hφ a b
    have hs : ContMDiff ((𝓘(ℝ,S.model)).prod 𝓘(ℝ,Y.model)) 𝓘(ℝ,Y.model) ∞
        (Prod.snd : S.carrier × Y.model → Y.model) := contMDiff_snd
    intro q hq
    have hd : ContMDiffAt 𝓘(ℝ,Y.model) 𝓘(ℝ,ℂ) ∞ k q.2 :=
      contMDiffAt_iff_contDiffAt.mpr (hk.contDiffAt (c.open_target.mem_nhds hq.2))
    exact (hd.comp q (hs q)).contMDiffWithinAt
  · intro s hs z hz
    have h := hi s hs (fiberPoint Y Y (e s) p z)
      (toFiber Y Y (e s) p z a) (toFiber Y Y (e s) p z b)
    dsimp only at h
    have hp : e s (fiberPoint Y Y (e s) p z) = c.symm z := (e s).apply_symm_apply _
    rw [hp,imageOfChartVector Y _ (he _ hs) (hinv _ hs) p z hz a,
      imageOfChartVector Y _ (he _ hs) (hinv _ hs) p z hz b] at h
    exact h

/-- The forward coordinate differential on a fiber in the unitary model. -/
theorem unitaryFromFiber (Y : ComplexManifold.{0}) (e : Y.carrier ≃ Y.carrier)
    (he : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target)
    (v : Y.model) :
    fromFiber Y Y e p z v =
      tangentD ℂ Y.model Y.model (chartAt Y.model p) ((chartAt Y.model p).symm z)
        (tangentD ℂ Y.model Y.model e (fiberPoint Y Y e p z) v) := by
  let c := chartAt Y.model p
  let x := fiberPoint Y Y e p z
  have ex : e x = c.symm z := e.apply_symm_apply _
  have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c (e x) := by
    rw [ex]
    exact ((show ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) 1 c c.source from
      contMDiffOn_chart).contMDiffAt (c.open_source.mem_nhds (c.map_target hz))).mdifferentiableAt
        (by simp)
  change tangentD ℝ Y.model Y.model (c ∘ e) x v = _
  rw [underlyingTangent (hc.comp x (he x))]
  have hd : tangentD ℂ Y.model Y.model (c ∘ e) x v =
      tangentD ℂ Y.model Y.model c (e x) (tangentD ℂ Y.model Y.model e x v) :=
    congrArg (fun d : Y.model →L[ℂ] Y.model => d v)
      (hc.hasMFDerivAt.comp x (he x).hasMFDerivAt).mfderiv
  rw [hd,ex]

theorem unitaryProductJ (Y : ComplexManifold.{0}) (e : Y.carrier ≃ Y.carrier)
    (he : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e)
    (hinv : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) e.symm)
    (p : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target)
    (a : Y.model) : productJ Y Y e p z a = Complex.I • a := by
  let c := chartAt Y.model p
  have hd : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c.symm z :=
    ((show ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) 1 c.symm c.target from
      contMDiffOn_chart_symm).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) c (c.symm z) :=
    ((show ContMDiffOn 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) 1 c c.source from
      contMDiffOn_chart).contMDiffAt (c.open_source.mem_nhds (c.map_target hz))).mdifferentiableAt
        (by simp)
  have hr : tangentD ℂ Y.model Y.model (c ∘ c.symm) z = tangentD ℂ Y.model Y.model id z := by
    have h : c ∘ c.symm =ᶠ[𝓝 z] id := (c.open_target.eventually_mem hz).mono fun _ ht => c.right_inv ht
    exact h.mfderiv_eq
  have hm : tangentD ℂ Y.model Y.model (c ∘ c.symm) z a =
      tangentD ℂ Y.model Y.model c (c.symm z) (tangentD ℂ Y.model Y.model c.symm z a) :=
    congrArg (fun d : Y.model →L[ℂ] Y.model => d a)
      (hc.hasMFDerivAt.comp z hd.hasMFDerivAt).mfderiv
  rw [hr] at hm
  change fromFiber Y Y e p z (Complex.I • toFiber Y Y e p z a) = _
  rw [unitaryFromFiber Y e he p z hz, map_smul, map_smul, imageOfChartVector Y e he hinv p z hz]
  exact congrArg (Complex.I • ·) (hm.symm.trans
    (congrArg (fun d : Y.model →L[ℂ] Y.model => d a) (mfderiv_id (I := 𝓘(ℂ,Y.model)) (x := z))))

theorem smoothProductJ (S Y : ComplexManifold.{0}) (U : Set S.carrier)
    (e : S.carrier → Y.carrier ≃ Y.carrier)
    (he : ∀ s ∈ U, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e s))
    (hinv : ∀ s ∈ U, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (e s).symm)
    (p : Y.carrier) (a : Y.model) :
    SmoothCoordinate S Y U p (E := Y.model) (fun s _ z => productJ Y Y (e s) p z a) :=
  ⟨fun _ => Complex.I • a,contMDiffOn_const,
    fun s hs z hz => (unitaryProductJ Y (e s) (he s hs) (hinv s hs) p z hz a).symm⟩

def UnitaryModel.metric (M : UnitaryModel S Y) (hne : S.carrier → Nonempty Y.carrier)
    (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (hi : ∀ i s, s ∈ M.patch i → ∀ (y : Y.carrier) (u v : Y.model),
      let d := tangentD ℂ Y.model Y.model (M.e i s) y
      w.eval (M.e i s y,d u,d v) = w.eval (y,u,v)) :
    FiberwiseKahlerMetric (M.family hne) where
  form _ := w
  kahler _ := hw
  smooth i := unitaryCoordinates S Y _ (M.e i) (M.hol i) (M.holInv i) w hw (hi i)

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
