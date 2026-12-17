import ComplexFiberBundle.Geometry.HiggsBundles.AssociatedFieldData

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Definition411
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open NzLean.NonlinearHarmonicMetrics.Definition55
open NzLean.NonlinearHarmonicMetrics.Definition56
open ComplexFiberBundle.Geometry.ChernConnections.Canonical

namespace ComplexFiberBundle.Geometry.HiggsBundles.Assoc58

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

local instance fieldRealAtlas (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier :=
  Submersion.underlyingRealManifold (E := M.model) (X := M.carrier)

private theorem symmetric_re (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (y : Y.carrier) (a b : Y.model) :
    (w.eval (y,a,b)).re = (w.eval (y,b,a)).re := by
  rw [hw.hermitian, Complex.star_def, Complex.conj_re]

private theorem complex_re (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (y : Y.carrier) (a b : Y.model) :
    (w.eval (y,Complex.I • a,b)).re = (w.eval (y,a,b)).im := by
  rw [symmetric_re w hw, hw.smul, hw.hermitian y b a, Complex.star_def]
  simp [Complex.mul_re]

private def realTensor (Y : ComplexManifold.{0}) (w : SuspendedMetric.Tensor Y)
    (hw : SuspendedMetric.Kahler Y w) (y : Y.carrier) : Y.model →L[ℝ] Y.model →L[ℝ] ℝ := by
  letI : FiniteDimensional ℝ Y.model := FiniteDimensional.trans ℝ ℂ Y.model
  have add (a b c : Y.model) :
      (w.eval (y,a,b+c)).re = (w.eval (y,a,b)).re + (w.eval (y,a,c)).re := by
    rw [hw.add, Complex.add_re]
  have smul (r : ℝ) (a b : Y.model) :
      (w.eval (y,a,r • b)).re = r • (w.eval (y,a,b)).re := by
    rw [← Complex.coe_smul, hw.smul]
    simp [Complex.mul_re]
  let t : Y.model →ₗ[ℝ] Y.model →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b : Y.model => (w.eval (y,a,b)).re)
      (fun a b c => by
        rw [symmetric_re w hw, add, symmetric_re w hw y c a, symmetric_re w hw y c b])
      (fun r a b => by
        rw [symmetric_re w hw, smul, symmetric_re w hw y b a]) add smul
  exact LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp t)

private theorem realDerivative {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Y.model M] [ChartedSpace Y.model N] {φ : M → N} {y : M}
    (h : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) φ y) (v : Y.model) :
    tangentD ℝ Y.model Y.model φ y v = tangentD ℂ Y.model Y.model φ y v :=
  congrArg (fun A : Y.model →L[ℝ] Y.model => A v)
    (mfderiv_real_of_holomorphic h).mfderiv

private theorem realCoefficient (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (e : FiberCoordinate Y.model Y.carrier) (u v z : Y.model) (hz : z ∈ e.map.target) :
    metricIn e (realTensor Y w hw) u v z =
      (SuspendedMetric.coefficient Y w e.map.symm u v z).re := by
  change (w.eval (e.map.symm z, tangentD ℝ Y.model Y.model e.map.symm z u,
    tangentD ℝ Y.model Y.model e.map.symm z v)).re = _
  rw [realDerivative (e.inverse_holomorphic z hz), realDerivative (e.inverse_holomorphic z hz)]
  rfl

private theorem imaginaryCoefficient (w : SuspendedMetric.Tensor Y) (hw : SuspendedMetric.Kahler Y w)
    (e : FiberCoordinate Y.model Y.carrier) (u v z : Y.model) (hz : z ∈ e.map.target) :
    metricIn e (realTensor Y w hw) (Complex.I • u) v =ᶠ[𝓝 z]
      fun x => (SuspendedMetric.coefficient Y w e.map.symm u v x).im := by
  filter_upwards [e.map.open_target.mem_nhds hz] with x hx
  rw [realCoefficient w hw e _ _ x hx]
  change (w.eval (e.map.symm x, tangentD ℂ Y.model Y.model e.map.symm x (Complex.I • u),
    tangentD ℂ Y.model Y.model e.map.symm x v)).re = _
  rw [map_smul, complex_re w hw]
  rfl

/-- The real metric of the Hermitian tensor, in the fibre coordinates of Definition 4.11.
The fundamental form is the imaginary part, by linearity in the second slot. -/
def kahlerReal (Y : ComplexManifold.{0}) (w : SuspendedMetric.Tensor Y)
    (hw : SuspendedMetric.Kahler Y w) : KahlerMetric Y.model Y.carrier where
  tensor := realTensor Y w hw
  symmetric := symmetric_re w hw
  positive := hw.positive
  hermitian y u v := by
    change (w.eval (y,Complex.I • u,Complex.I • v)).re = (w.eval (y,u,v)).re
    rw [complex_re w hw, hw.smul]
    simp [Complex.mul_im]
  smooth e u v := by
    have h := hw.smooth e.map.open_target e.map.symm
      (fun z hz => (e.inverse_holomorphic z hz).mdifferentiableWithinAt) u v
    exact (Complex.reCLM.contDiff.comp_contDiffOn h).congr (realCoefficient w hw e u v)
  closed e z hz u v t := by
    rw [(imaginaryCoefficient w hw e v t z hz).fderiv_eq,
        (imaginaryCoefficient w hw e t u z hz).fderiv_eq,
        (imaginaryCoefficient w hw e u v z hz).fderiv_eq]
    exact hw.closed e.map.open_target e.map.symm
      (fun x hx => (e.inverse_holomorphic x hx).mdifferentiableWithinAt) z hz u v t

theorem kahlerReal_action (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (w : SuspendedMetric.Tensor Y)
    (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) :
    IsometricAction C (kahlerReal Y w hw) := by
  intro k y u v
  have hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun z : Y.carrier => C.hom k • z) :=
    Q.actionHol.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  change (w.eval (C.hom k • y, tangentD ℝ Y.model Y.model (fun z : Y.carrier => C.hom k • z) y u,
    tangentD ℝ Y.model Y.model (fun z : Y.carrier => C.hom k • z) y v)).re = (w.eval (y,u,v)).re
  rw [realDerivative (hf y), realDerivative (hf y)]
  exact congrArg Complex.re (hi k y u v)

private theorem realFieldInChart (p : Y.carrier) (V : Y.carrier → Y.model) (z : Y.model)
    (hz : z ∈ (chartAt Y.model p).target) :
    fieldIn (adapted Y.model p) V =ᶠ[𝓝 z]
      NzLean.NonlinearHarmonicMetrics.Definition55.fieldInChart Y p V := by
  let e := adapted Y.model p
  filter_upwards [e.map.open_target.mem_nhds hz] with x hx
  exact realDerivative (e.holomorphic _ (e.map.map_target hx)) (V (e.map.symm x))

/-- The compact infinitesimal action takes values in the infinitesimal
automorphism algebra of the actual Hermitian tensor of Definition 5.5. -/
theorem tauK_aut (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (C : CompactLieInclusion H.model K H.carrier J) (w : SuspendedMetric.Tensor Y)
    (hw : SuspendedMetric.Kahler Y w) (hi : Isometric C w) :
    ∀ a : LinearMap.range (tauK C Y), a.val ∈ infinitesimalAut Y w := by
  intro a
  obtain ⟨hol, kill⟩ := tauK_fields Q C (kahlerReal Y w hw) (kahlerReal_action Q C w hw hi) a
  apply (mem_infinitesimalAut_iff Y w a.val).mpr
  constructor
  · intro p z hz
    exact ((realFieldInChart p a.val z hz).differentiableAt_iff.mp
      (hol (adapted Y.model p) z hz)).differentiableWithinAt
  · intro p z hz u v
    let e := adapted Y.model p
    have hh := realFieldInChart p a.val z hz
    have hg : metricIn e (realTensor Y w hw) u v =ᶠ[𝓝 z]
        fun x => (SuspendedMetric.coefficient Y w e.map.symm u v x).re := by
      filter_upwards [e.map.open_target.mem_nhds hz] with x hx
      exact realCoefficient w hw e u v x hx
    have h := kill e z hz u v
    change fderiv ℝ (metricIn e (realTensor Y w hw) u v) z (fieldIn e a.val z) +
      metricIn e (realTensor Y w hw) (fderiv ℝ (fieldIn e a.val) z u) v z +
      metricIn e (realTensor Y w hw) u (fderiv ℝ (fieldIn e a.val) z v) z = 0 at h
    rw [hg.fderiv_eq, hh.eq_of_nhds, hh.fderiv_eq, realCoefficient w hw e _ _ z hz,
      realCoefficient w hw e _ _ z hz] at h
    exact h

end ComplexFiberBundle.Geometry.HiggsBundles.Assoc58
end
