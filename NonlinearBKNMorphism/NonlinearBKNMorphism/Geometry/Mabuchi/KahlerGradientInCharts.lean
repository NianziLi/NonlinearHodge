import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerVolumeCharts

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Manifold Topology BigOperators
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative

namespace ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

/- The contraction equation and the volume variation are the two local
   conclusions of variationOfKahlerVolume used below. The real divergence
   formula expresses the same Lie derivative in Lebesgue coordinates. -/

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

abbrev field (A : Forms n Y) (u : Y → ℝ) (c : Patch n Y) :=
  localGrad (A c) (u ∘ c.param)

def gradR (A : Forms n Y) (u : Y → ℝ) (c : Patch n Y) (x : RealCoord n) : RealCoord n :=
  (realAxes n).symm (field A u c (realAxes n x))

structure FirstVariation (om : ℝ → Forms n Y) (u : Y → ℝ) (t : ℝ) : Prop where
  kahler : Kahler (om t)
  potential : SmoothPotential (n := n) u
  contraction : ∀ (c : Patch n Y) z, z ∈ c.dom →
    om t c z (field (om t) u c z) = dcOne (u ∘ c.param) z
  volumeRate : ∀ (c : Patch n Y) z, z ∈ c.dom →
    HasDerivAt (fun s => volumeCoefficient (om s c z))
      (lieVolume (om t c) (field (om t) u c) z) t

variable {om : ℝ → Forms n Y} {u : Y → ℝ} {t : ℝ}

lemma gradSmooth (v : FirstVariation om u t) (c : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) : ContDiffAt ℝ ∞ (field (om t) u c) z := by
  have ha := (v.kahler.1 c).1.contDiffAt (c.openDom.mem_nhds hz)
  have hf := (v.potential.2 c).contDiffAt (c.openDom.mem_nhds hz)
  have hp : ContDiffAt ℝ ∞ (dcOne (u ∘ c.param)) z :=
    ((clmAt (rotateCovector n) _).comp z (dSmooth hf)).neg
  refine smoothSolution ha hp ?_ ?_
  · filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact (good_in_chart v.kahler c hw).2
  · filter_upwards [c.openDom.mem_nhds hz] with w hw
    exact v.contraction c w hw

lemma gradSmoothR (v : FirstVariation om u t) (c : Patch n Y) {x : RealCoord n}
    (hx : x ∈ realDom c) : ContDiffAt ℝ ∞ (gradR (om t) u c) x := by
  have h := (gradSmooth v c hx).comp x (clmAt (realAxes n).toContinuousLinearMap x)
  exact (clmAt (realAxes n).symm.toContinuousLinearMap _).comp x h

/-- The frozen-field pullback changes the frame by id + s DW.
    Differentiating its determinant gives the trace term in the
    coordinate expression for the Lie derivative of the volume. -/
private lemma lieVolumeTrace (A : Coord n → Bilinear n) (W : Coord n → Coord n)
    (z : Coord n) (hw : DifferentiableAt ℝ W z) {q : ℝ}
    (h : HasDerivAt (fun s : ℝ => volumeCoefficient (A (z + s • W z))) q 0) :
    lieVolume A W z = frameTrace (fderiv ℝ W z) * volumeCoefficient (A z) + q := by
  let P := fderiv ℝ W z
  have hd := ((frameDetD P).mul h).deriv
  have hframe0 : ContinuousLinearMap.id ℝ (Coord n) + (0 : ℝ) • P =
      ContinuousLinearMap.id ℝ (Coord n) := by
    apply ContinuousLinearMap.ext
    intro a
    change a + (0 : ℝ) • P a = a
    simp only [zero_smul,add_zero]
  rw [hframe0,frameId,Matrix.det_one,one_mul] at hd
  simp only [zero_smul,add_zero] at hd
  unfold lieVolume
  refine Eq.trans ?_ hd
  apply congrArg (fun g : ℝ → ℝ => deriv g 0)
  funext s
  refine Eq.trans ?_ (volumeInFrame (A (z + s • W z))
    (ContinuousLinearMap.id ℝ (Coord n) + s • P))
  apply congrArg (volumeCoefficient (m := n))
  first
  | rfl
  | have hi : HasFDerivAt (fun y : Coord n => y)
        (ContinuousLinearMap.id ℝ (Coord n)) z :=
      (ContinuousLinearMap.id ℝ (Coord n)).hasFDerivAt
    have hs := hw.hasFDerivAt.const_smul s
    have hp : fderiv ℝ (fun y : Coord n => y + s • W y) z =
        ContinuousLinearMap.id ℝ (Coord n) + s • P := (hi.add hs).fderiv
    exact congrArg (frameForm (A (z + s • W z))) hp

private lemma traceEqDiv (v : FirstVariation om u t) (c : Patch n Y)
    {x : RealCoord n} (hx : x ∈ realDom c) :
    frameTrace (fderiv ℝ (field (om t) u c) (realAxes n x)) = divR (gradR (om t) u c) x := by
  let W := field (om t) u c
  have hd := realRepDeriv (x := x) (g := W) ((gradSmooth v c hx).differentiableAt (by simp))
  unfold frameTrace divR
  apply Finset.sum_congr rfl
  intro i _
  have hi : HasFDerivAt (fun y => gradR (om t) u c y i)
      ((projectionR i).comp (realRep (fderiv ℝ W (realAxes n x)))) x :=
    (projectionR i).hasFDerivAt.comp x hd
  rw [hi.fderiv]
  change frameMatrix (fderiv ℝ W (realAxes n x)) i i =
    (realAxes n).symm (fderiv ℝ W (realAxes n x) (realAxes n (basisRay i))) i
  rw [realAxes_ray]
  rfl

/-- In real coordinates the Lie derivative of the volume has coefficient
    dρ(W) + ρ div W. -/
theorem densityRate (v : FirstVariation om u t) (c : Patch n Y)
    {x : RealCoord n} (hx : x ∈ realDom c) :
    HasDerivAt (fun s => rho (om s) c x)
      (fderiv ℝ (rho (om t) c) x (gradR (om t) u c x) +
        divR (gradR (om t) u c) x * rho (om t) c x) t := by
  let z := realAxes n x
  let W := field (om t) u c
  let A := om t c
  let F : Coord n → ℝ := fun y => volumeCoefficient (A y)
  have ha : DifferentiableAt ℝ A z :=
    ((v.kahler.1 c).1.contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ W z :=
    (gradSmooth v c hx).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ F z :=
    ((coeffSmooth (A z)).differentiableAt (by simp)).comp z ha
  have hd : HasDerivAt (fun s : ℝ => volumeCoefficient (A (z + s • W z)))
      (fderiv ℝ F z (W z)) 0 := lineD hf (W z)
  have hl := lieVolumeTrace A W z hw hd
  have hspace : fderiv ℝ (rho (om t) c) x (gradR (om t) u c x) =
      densityScale n * fderiv ℝ F z (W z) := by
    have hrho : DifferentiableAt ℝ (rho (om t) c) x :=
      (rhoSmooth v.kahler c hx).differentiableAt (by simp)
    have h1 := lineD hrho (gradR (om t) u c x)
    have h2 := hd.const_mul (densityScale n)
    apply h1.unique
    apply h2.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun s => by
      change densityScale n * volumeCoefficient
          (A (realAxes n (x + s • (realAxes n).symm (W z)))) =
        densityScale n * volumeCoefficient (A (z + s • W z))
      rw [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]
  have htime := (v.volumeRate c z hx).const_mul (densityScale n)
  have hr : densityScale n * lieVolume A W z =
      fderiv ℝ (rho (om t) c) x (gradR (om t) u c x) +
        divR (gradR (om t) u c) x * rho (om t) c x := by
    rw [hl,hspace,← traceEqDiv v c hx]
    have aux (k p a q : ℝ) : k * (p * a + q) = k * q + p * (k * a) := by ring
    exact aux (densityScale n) (frameTrace (fderiv ℝ W z))
      (volumeCoefficient (A z)) (fderiv ℝ F z (W z))
  rw [← hr]
  exact htime

variable [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]

def selectedChart (n : ℕ) {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] (y : Y) : Patch n Y :=
  Classical.choose (patchCover (n := n) y)

lemma selected_mem (y : Y) : y ∈ chartSet (selectedChart n y) :=
  Classical.choose_spec (patchCover (n := n) y)

/-- The scalar df(grad_g u), evaluated in a chosen chart. The following
    lemma proves agreement with every other parametrization. -/
def gradientAction (A : Forms n Y) (u f : Y → ℝ) (y : Y) : ℝ :=
  let c := selectedChart n y
  let z := reader c y
  fderiv ℝ (f ∘ c.param) z (field A u c z)

theorem action_in_chart (v : FirstVariation om u t) {f : Y → ℝ}
    (hf : ∀ (c : Patch n Y) z, z ∈ c.dom → DifferentiableAt ℝ (f ∘ c.param) z)
    (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    gradientAction (om t) u f (c.param z) =
      fderiv ℝ (f ∘ c.param) z (field (om t) u c z) := by
  let d := selectedChart n (c.param z)
  have hy : c.param z ∈ chartSet d := selected_mem _
  let g := changeParam c d
  let P := fderiv ℝ g z
  obtain ⟨hgz,hg,he⟩ := transition_data c d hz hy
  have hR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  have hI (a : Coord n) : P (Complex.I • a) = Complex.I • P a := by
    have hp : P = (fderiv ℂ g z).restrictScalars ℝ :=
      (hg.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hp]
    exact map_smul (fderiv ℂ g z) _ _
  have hcomp (q : Y → ℝ) (hq : DifferentiableAt ℝ (q ∘ d.param) (g z)) :
      fderiv ℝ (q ∘ c.param) z = (fderiv ℝ (q ∘ d.param) (g z)).comp P := by
    apply HasFDerivAt.fderiv
    apply (hq.hasFDerivAt.comp z hR.hasFDerivAt).congr_of_eventuallyEq
    exact he.mono fun x hx => congrArg q hx
  have ht (a b : Coord n) : om t c z a b = om t d (g z) (P a) (P b) :=
    v.kahler.2 c d z g hz hgz hg he a b
  have hi : Function.Injective P := by
    intro a b hab
    apply pairInjective (good_in_chart v.kahler c hz).2
    apply ContinuousLinearMap.ext
    intro w
    rw [ht a w,ht b w,hab]
  have hs : Function.Surjective P := ontoEnd P.toLinearMap hi
  have hu : DifferentiableAt ℝ (u ∘ d.param) (g z) :=
    ((v.potential.2 d).contDiffAt (d.openDom.mem_nhds hgz)).differentiableAt (by simp)
  have hw : P (field (om t) u c z) = field (om t) u d (g z) := by
    apply pairInjective (good_in_chart v.kahler d hgz).2
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨a,rfl⟩ := hs w
    rw [← ht,v.contraction c z hz,v.contraction d (g z) hgz,
      dcOne_apply,dcOne_apply,hcomp u hu,ContinuousLinearMap.comp_apply,hI]
  change fderiv ℝ (f ∘ d.param) (g z) (field (om t) u d (g z)) = _
  rw [hcomp f (hf d (g z) hgz),ContinuousLinearMap.comp_apply,hw]

end ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
end
