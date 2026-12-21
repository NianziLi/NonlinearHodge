import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKScalarVariation
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTrace
import NonlinearBKNMorphism.Geometry.Correspondence.ChernGerm
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexJacobian

/-!
# Scalar curvature in an arbitrary holomorphic coordinate germ

The real trace formula for contraction is independent of coordinates.
The Jacobian contribution to the logarithm of the volume density is
the log squared norm of a nonvanishing holomorphic determinant, so it
disappears from its Levi form. The source form need only agree with
the pullback near the chosen point.
-/

noncomputable section

open Filter Set
open scoped ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.WeakPrimitive.Distributional
open ComplexFiberBundle.Geometry.KahlerFibrations.CscK
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NonlinearBKNMorphism.Subfibrations

namespace NonlinearBKNMorphism.Polarized.Jumping

open private density_change from NonlinearBKNMorphism.Geometry.KahlerFibrations.KahlerVolumeDensity
open private inversePair skewPair from NonlinearBKNMorphism.Geometry.KahlerFibrations.DistributionalKahlerTrace
open private trace_axis dualAxis_lower dualAxis from NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKScalarVariation
open private rTrace_linear from NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKAntiTrace

set_option maxHeartbeats 900000

variable {n : ℕ}

private theorem trace_formula {A B : Bilinear n} (ha : ∀ v, A v v = 0)
    (hb : ∀ v, B v v = 0) (hi : A.IsInvertible) :
    traceA A B = 2⁻¹ * LinearMap.trace ℝ (Coord n) (A.inverse.comp B).toLinearMap := by
  rw [trace_axis,← rTrace_linear,rTrace]
  apply congrArg ((2 : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro i _
  let e := realFrame n i
  let v := A.inverse (B e)
  change B (dualAxis A i) e = delta i v
  rw [← dualAxis_lower hi i,skewPair ha,show A v = B e from inversePair A hi _,skewPair hb]

private theorem invertible_pull {A T : Bilinear n} (D : EndR n) (hd : Function.Bijective D)
    (hi : A.IsInvertible) (ht : ∀ v w, T v w = A (D v) (D w)) : T.IsInvertible := by
  obtain ⟨e,he⟩ := hi
  let d := LinearEquiv.ofBijective D.toLinearMap hd
  have ht' (v w) : T v w = (e (D v)) (D w) := by
    rw [ht,← he]
    rfl
  have h : Function.Injective T.toLinearMap := by
    intro a b h
    apply hd.1
    apply e.injective
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := hd.2 y
    rw [← ht',← ht']
    exact DFunLike.congr_fun (show T a = T b from h) w
  have s : Function.Surjective T.toLinearMap := by
    intro p
    let f := p.comp d.symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨b,hb⟩ := e.surjective f
    obtain ⟨v,hv⟩ := hd.2 b
    refine ⟨v,?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change T v w = p w
    rw [ht',hv,hb]
    exact congrArg p (d.symm_apply_apply w)
  exact ⟨(LinearEquiv.ofBijective T.toLinearMap ⟨h,s⟩).toContinuousLinearEquiv,rfl⟩

theorem contraction_pullback {A T B C : Bilinear n}
    (ha : ∀ v, A v v = 0) (hb : ∀ v, B v v = 0) (hi : A.IsInvertible)
    (D : EndR n) (hd : Function.Bijective D)
    (ht : ∀ v w, T v w = A (D v) (D w)) (hc : ∀ v w, C v w = B (D v) (D w)) :
    traceA T C = traceA A B := by
  have hT := invertible_pull D hd hi ht
  rw [trace_formula (fun v => (ht v v).trans (ha _)) (fun v => (hc v v).trans (hb _)) hT,
    trace_formula ha hb hi]
  let d := LinearEquiv.ofBijective D.toLinearMap hd
  have H : d.conj (T.inverse.comp C).toLinearMap = (A.inverse.comp B).toLinearMap := by
    obtain ⟨e,he⟩ := hi
    apply LinearMap.ext
    intro a
    obtain ⟨v,rfl⟩ := hd.2 a
    change D (T.inverse (C (d.symm (d v)))) = A.inverse (B (D v))
    rw [d.symm_apply_apply]
    apply e.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w,rfl⟩ := hd.2 z
    change e.toContinuousLinearMap (D (T.inverse (C v))) (D w) =
      e.toContinuousLinearMap (A.inverse (B (D v))) (D w)
    rw [he,← ht,inversePair T hT,inversePair A ⟨e,he⟩,hc]
  rw [← H,LinearMap.trace_conj']

private def jac (g : Coord n → Coord n) (x : Coord n) : ℂ :=
  LinearMap.det (fderiv ℂ g x).toLinearMap

private theorem smooth_germ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {x : Coord n} {f : Coord n → F}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℂ ∞ f x := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp h
  exact (differentiableOn_contDiffOn_complex ho
    (fun z hz => (hU hz).differentiableWithinAt)).contDiffAt (ho.mem_nhds hx)

private theorem jac_smooth {g : Coord n → Coord n} {x : Coord n}
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) : ContDiffAt ℂ ∞ (jac g) x := by
  have d : Differentiable ℂ (fun L : Coord n →L[ℂ] Coord n => LinearMap.det L.toLinearMap) := by
    let b := Module.finBasis ℂ (Coord n)
    have hc (i j) :
        Differentiable ℂ (fun L : Coord n →L[ℂ] Coord n => b.repr (L (b j)) i) :=
      (b.coord i).toContinuousLinearMap.differentiable.comp
        (ContinuousLinearMap.apply ℂ (Coord n) (b j)).differentiable
    simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
    fun_prop
  apply smooth_germ
  filter_upwards [hg.eventually_nhds] with y hy
  exact (d _).comp y (differentiableAt_jacobian hy)

private theorem real_jac {g : Coord n → Coord n} {x : Coord n} (hg : DifferentiableAt ℂ g x) :
    |(fderiv ℝ g x).det| = ‖jac g x‖ ^ 2 := by
  rw [hg.fderiv_restrictScalars ℝ]
  change |LinearMap.det ((fderiv ℂ g x).toLinearMap.restrictScalars ℝ)| = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _)]
  rfl

private theorem curv_levi {f : Coord n → ℝ} {x : Coord n} (h : ContDiffAt ℝ ∞ f x)
    (v w : Coord n) : curv f x v w = levi f x ![v,w] / 2 := by
  rw [curv_apply,levi_apply h]

theorem scalar_pullback {U : Set (Coord n)} {A : Coord n → Bilinear n}
    (hU : IsOpen U) (hA : LocalKahler U A)
    (x : Coord n) (g : Coord n → Coord n) (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y)
    (hinv : Function.Bijective (fderiv ℂ g x)) (hx : g x ∈ U)
    {T : Coord n → Bilinear n}
    (hT : ∀ᶠ z in 𝓝 x, ∀ v w, T z v w = A (g z) (fderiv ℝ g z v) (fderiv ℝ g z w)) :
    scalar T x = scalar A (g x) := by
  have hD : Function.Bijective (fderiv ℝ g x) := by
    rw [hg.self_of_nhds.fderiv_restrictScalars ℝ]
    exact hinv
  have hj : jac g x ≠ 0 := (LinearEquiv.ofBijective
    (fderiv ℂ g x).toLinearMap hinv).isUnit_det'.ne_zero
  have hq := jac_smooth hg
  have hs : ContDiffAt ℝ ∞ (logDens A) (g x) := by
    have d := hA.1.contDiffAt (hU.mem_nhds hx)
    have d' : ContDiffAt ℝ ∞ (fun p : ℝ × Coord n => A p.2) (0,g x) :=
      d.comp (0,g x) contDiffAt_snd
    have h := logDens_smoothAt (η := fun _ => A) (t := 0) hA hx d'
    exact h.comp (g x) (f := fun z => (0,z)) (contDiffAt_const.prodMk contDiffAt_id)
  have he : logDens T =ᶠ[𝓝 x] fun z =>
      logDens A (g z) + Real.log (‖jac g z‖ ^ 2) := by
    filter_upwards [hT,hg,hq.continuousAt.eventually_ne hj,
      hg.self_of_nhds.continuousAt.eventually (hU.eventually_mem hx)] with z ht hz hn hu
    have hp : 0 < symplecticDensity (A (g z)) :=
      (kahlerGradientIn_spec (hA.2.2 _ hu).2.2.1 0).1
    rw [logDens,density_change (fderiv ℝ g z) ht,real_jac hz,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hn)) hp.ne',add_comm]
    rfl
  have hgc := smooth_germ hg
  have hlog : ContDiffAt ℝ ∞ (logDens T) x :=
    ((hs.comp x (hgc.restrict_scalars ℝ)).add
      (((hq.restrict_scalars ℝ).norm_sq ℂ).log
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hj)))).congr_of_eventuallyEq he
  have hl : levi (logDens A ∘ g) x = levi (logDens T) x := by
    have h := Bochner.Line.Atlas.levi_root (f := logDens A ∘ g) hq hj hlog 1
      (by filter_upwards [he] with z hz; rw [hz,add_sub_cancel_right,one_mul]; rfl)
    exact h.trans (one_smul _ _)
  have hc (v w : Coord n) : curv (logDens T) x v w =
      curv (logDens A) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
    rw [curv_levi hlog,curv_levi hs,← hl,levi_pull hs hgc,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have e : fderiv ℝ g x ∘ ![v,w] = ![fderiv ℝ g x v,fderiv ℝ g x w] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
  have hb (v : Coord n) : curv (logDens A) (g x) v v = 0 := by
    rw [curv_apply,sub_self,zero_div]
  exact congrArg Neg.neg (contraction_pullback (hA.2.2 _ hx).1 hb (local_invertible hA hx)
    (fderiv ℝ g x) hD hT.self_of_nhds hc)

end NonlinearBKNMorphism.Polarized.Jumping
