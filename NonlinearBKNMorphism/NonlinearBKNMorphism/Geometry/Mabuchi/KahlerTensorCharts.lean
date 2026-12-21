import NonlinearBKNMorphism.Geometry.Mabuchi.SmoothJetFamilies
import NonlinearBKNMorphism.Geometry.Mabuchi.CompactOpenMetricPairControl

noncomputable section

open Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization
open NzLean.NonlinearHarmonicMetrics.CompactOpenMetricPairControl

namespace ComplexFiberBundle.Geometry.Mabuchi.KahlerTensorCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/- For the properness argument in Lemma 5.26 we need the chart metric
corresponding to r(ω)(u,v) = ω(u,Jv). Here the chart transformation law
and the pullback equation are verified using the real differential of
the holomorphic coordinate expressions. -/

private def dx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (p q : X) (f : X → X) (x : X) : E →L[ℝ] E :=
  fderiv ℝ (fun z : E => chartAt E q (f ((chartAt E p).symm z))) (chartAt E p x)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]

private lemma holomorphicChart {p q x : X} {f : X → X}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hp : x ∈ (chartAt E p).source) (hq : f x ∈ (chartAt E q).source) :
    DifferentiableAt ℂ (fun z : E => chartAt E q (f ((chartAt E p).symm z)))
      (chartAt E p x) := by
  have hi : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E)
      (fun z : E => (chartAt E p).symm z) (chartAt E p x) := by
    exact mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,E))
      (ChartedSpace.chart_mem_atlas p) ((chartAt E p).map_source hp)
  have ho : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun y : X => chartAt E q y)
      (f ((chartAt E p).symm (chartAt E p x))) := by
    rw [(chartAt E p).left_inv hp]
    exact mdifferentiableAt_atlas (I := 𝓘(ℂ,E))
      (ChartedSpace.chart_mem_atlas q) hq
  exact mdifferentiableAt_iff_differentiableAt.mp
    (ho.comp (chartAt E p x) ((hf _).comp (chartAt E p x) hi))

private lemma dx_complex {p q x : X} {f : X → X}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hp : x ∈ (chartAt E p).source) (hq : f x ∈ (chartAt E q).source) (v : E) :
    dx E p q f x (Complex.I • v) = Complex.I • dx E p q f x v := by
  have h := (holomorphicChart hf hp hq).hasFDerivAt.restrictScalars ℝ
  unfold dx
  rw [h.fderiv]
  exact map_smul (fderiv ℂ (fun z : E => chartAt E q (f ((chartAt E p).symm z)))
    (chartAt E p x)) Complex.I v

private lemma dx_comp {p q r x : X} {f g : X → X}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f)
    (hg : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) g)
    (hp : x ∈ (chartAt E p).source) (hq : f x ∈ (chartAt E q).source)
    (hr : g (f x) ∈ (chartAt E r).source) (v : E) :
    dx E p r (g ∘ f) x v = dx E q r g (f x) (dx E p q f x v) := by
  let F := fun z : E => chartAt E q (f ((chartAt E p).symm z))
  let G := fun z : E => chartAt E r (g ((chartAt E q).symm z))
  have he : F (chartAt E p x) = chartAt E q (f x) :=
    congrArg (fun y => chartAt E q (f y)) ((chartAt E p).left_inv hp)
  have hF : DifferentiableAt ℝ F (chartAt E p x) :=
    ((holomorphicChart hf hp hq).hasFDerivAt.restrictScalars ℝ).differentiableAt
  have hG : HasFDerivAt G (dx E q r g (f x)) (F (chartAt E p x)) := by
    rw [he]
    exact ((holomorphicChart hg hq hr).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt
  have h : HasFDerivAt (fun z : E => chartAt E r (g (f ((chartAt E p).symm z))))
      ((dx E q r g (f x)).comp (dx E p q f x)) (chartAt E p x) := by
    apply (hG.comp (chartAt E p x) hF.hasFDerivAt).congr_of_eventuallyEq
    have hc : ContinuousAt (fun z : E => f ((chartAt E p).symm z)) (chartAt E p x) :=
      hf.continuous.continuousAt.comp ((chartAt E p).symm.continuousAt
        ((chartAt E p).map_source hp))
    have hn : (chartAt E q).source ∈ 𝓝 (f ((chartAt E p).symm (chartAt E p x))) := by
      rw [(chartAt E p).left_inv hp]
      exact (chartAt E q).open_source.mem_nhds hq
    have ho : ∀ᶠ z in 𝓝 (chartAt E p x),
        f ((chartAt E p).symm z) ∈ (chartAt E q).source := hc hn
    filter_upwards [ho] with z hz
    change chartAt E r (g (f ((chartAt E p).symm z))) =
      chartAt E r (g ((chartAt E q).symm (chartAt E q (f ((chartAt E p).symm z)))))
    rw [(chartAt E q).left_inv hz]
  exact DFunLike.congr_fun h.fderiv v

private lemma dx_id {p x : X} (hp : x ∈ (chartAt E p).source) (v : E) :
    dx E p p id x v = v := by
  have h : HasFDerivAt (fun z : E => chartAt E p ((chartAt E p).symm z))
      (ContinuousLinearMap.id ℝ E) (chartAt E p x) := by
    apply (ContinuousLinearMap.id ℝ E).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [(chartAt E p).open_target.mem_nhds
      ((chartAt E p).map_source hp)] with z hz
    exact (chartAt E p).right_inv hz
  exact DFunLike.congr_fun h.fderiv v

private lemma dx_ne_zero {p x : X} (hp : x ∈ (chartAt E p).source)
    {v : E} (hv : v ≠ 0) : dx E p x id x v ≠ 0 := by
  intro h
  have he : dx E p p id x v = dx E x p id x (dx E p x id x v) :=
    dx_comp (f := id) (g := id) mdifferentiable_id mdifferentiable_id
      hp (mem_chart_source E x) hp v
  rw [dx_id hp,h,map_zero] at he
  exact hv he

private def onChart (w : X → Bil E) (p : X) (z : E) : Bil E := by
  classical
  exact if z ∈ (chartAt E p).target then insertJ (twoChart w p z) else 0

private lemma onChart_valid (w : X → Bil E) (p : X) (z : E)
    (hz : z ∈ (chartAt E p).target) (a b : E) :
    onChart w p z a b = twoChart w p z a (Complex.I • b) := by
  simp only [onChart,if_pos hz] <;> rfl

private lemma onChart_at (w : X → Bil E) {p x : X}
    (hp : x ∈ (chartAt E p).source) (a b : E) :
    onChart w p (chartAt E p x) a b =
      w x (dx E p x id x a) (Complex.I • dx E p x id x b) := by
  rw [onChart_valid w p _ ((chartAt E p).map_source hp)]
  change w ((chartAt E p).symm (chartAt E p x))
      (dx E p ((chartAt E p).symm (chartAt E p x)) id x a)
      (dx E p ((chartAt E p).symm (chartAt E p x)) id x (Complex.I • b)) = _
  rw [(chartAt E p).left_inv hp]
  rw [dx_complex (f := id) mdifferentiable_id hp (mem_chart_source E x) b]

private lemma symmetry {w : X → Bil E} (hw : IsKahler w) (x : X) (a b : E) :
    w x a (Complex.I • b) = w x b (Complex.I • a) := by
  rw [← hw.2.1 x a (Complex.I • b),smul_smul,Complex.I_mul_I,neg_one_smul,
    map_neg,hw.1.1 x (Complex.I • a) b,neg_neg]

/-- The chart presentation of the Riemannian metric associated to a
represented Kähler form, with zero extension off each chart target. -/
def metricOf {w0 : X → Bil E} (w : ↥(H0 w0)) : SmoothMetric E X where
  form := onChart w.val
  outside := by
    intro p z hz
    simp only [onChart,if_neg hz]
  smooth := by
    intro p z hz a b
    have hs : ContDiffAt ℝ ∞ (twoChart w.val p) z := (w.property.1.1.2 p z hz).1
    let J : Bil E →L[ℝ] Bil E := insertJ (E := E)
    have smoothLinear {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (P : V →L[ℝ] V) : ContDiff ℝ ∞ P := P.contDiff
    have hJ := smoothLinear (V := Bil E) J
    have h₁ : ContDiffAt ℝ ∞ (fun t : E × E × E => insertJ (twoChart w.val p t.1))
        (z,a,b) := hJ.contDiffAt.comp (z,a,b)
          (hs.comp (z,a,b) contDiff_fst.contDiffAt)
    have h₂ : ContDiffAt ℝ ∞ (fun t : E × E × E =>
        insertJ (twoChart w.val p t.1) t.2.1 t.2.2) (z,a,b) :=
      (h₁.clm_apply (contDiff_fst.comp contDiff_snd).contDiffAt).clm_apply
        (contDiff_snd.comp contDiff_snd).contDiffAt
    apply h₂.congr_of_eventuallyEq
    have hn : ∀ᶠ t : E × E × E in 𝓝 (z,a,b), t.1 ∈ (chartAt E p).target :=
      (continuous_fst.tendsto (z,a,b)) ((chartAt E p).open_target.mem_nhds hz)
    filter_upwards [hn] with t ht
    simp only [onChart,if_pos ht]
  symmetric := by
    intro p z hz a b
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (chartAt E p).source, chartAt E p x = z :=
      ⟨_,(chartAt E p).map_target hz,(chartAt E p).right_inv hz⟩
    rw [onChart_at w.val hx,onChart_at w.val hx]
    exact symmetry w.property.1 x _ _
  positive := by
    intro p z hz a ha
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (chartAt E p).source, chartAt E p x = z :=
      ⟨_,(chartAt E p).map_target hz,(chartAt E p).right_inv hz⟩
    rw [onChart_at w.val hx]
    exact w.property.1.2.2 x _ (dx_ne_zero hx ha)
  overlap := by
    intro p q x hp hq
    refine fun a b => ?_
    change onChart w.val p (chartAt E p x) a b =
      onChart w.val q (chartAt E q x) (dx E p q id x a) (dx E p q id x b)
    have he (v : E) : dx E p x id x v = dx E q x id x (dx E p q id x v) :=
      dx_comp (f := id) (g := id) mdifferentiable_id mdifferentiable_id
        hp hq (mem_chart_source E x) v
    rw [onChart_at w.val hp,onChart_at w.val hq,he a,he b]

/-- The chart metric pullback equation is precisely the pullback of the
original two-forms for a holomorphic self-map. -/
theorem pullsBack_iff {w0 : X → Bil E} (w k : ↥(H0 w0)) {f : X → X}
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) f) :
    PullsBack (metricOf w) (metricOf k) f ↔ k.val = pullTwo w.val f := by
  constructor
  · intro h
    funext x
    have hx := mem_chart_source E x
    have hy := mem_chart_source E (f x)
    have hz := (chartAt E x).map_source hx
    have hi : f ((chartAt E x).symm (chartAt E x x)) ∈ (chartAt E (f x)).source := by
      rw [(chartAt E x).left_inv hx]
      exact hy
    have he (a b : E) : w.val (f x) (dx E x (f x) f x a)
        (dx E x (f x) f x (Complex.I • b)) = k.val x a (Complex.I • b) := by
      have ht := h x (f x) (chartAt E x x) hz hi a b
      change onChart w.val (f x) (chartAt E (f x) (f ((chartAt E x).symm (chartAt E x x))))
        (dx E x (f x) f x a) (dx E x (f x) f x b) =
        onChart k.val x (chartAt E x x) a b at ht
      rw [(chartAt E x).left_inv hx,onChart_at w.val hy,onChart_at k.val hx] at ht
      simp only [dx_id hx,dx_id hy] at ht
      rw [dx_complex hf hx hy b]
      exact ht
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    have e := he a (-(Complex.I • b))
    have hI : Complex.I • (-(Complex.I • b)) = b := by
      rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
    rw [hI] at e
    exact e.symm
  · intro h p q z hz hq
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ (chartAt E p).source, chartAt E p x = z :=
      ⟨_,(chartAt E p).map_target hz,(chartAt E p).right_inv hz⟩
    rw [(chartAt E p).left_inv hx] at hq
    refine fun a b => ?_
    have he (v : E) : dx E x (f x) f x (dx E p x id x v) =
        dx E q (f x) id (f x) (dx E p q f x v) := by
      calc
        _ = dx E p (f x) f x v :=
          (dx_comp (f := id) (g := f) mdifferentiable_id hf hx
            (mem_chart_source E x) (mem_chart_source E (f x)) v).symm
        _ = _ := dx_comp (f := f) (g := id) hf mdifferentiable_id hx hq
          (mem_chart_source E (f x)) v
    change onChart w.val q (chartAt E q (f ((chartAt E p).symm (chartAt E p x))))
      (dx E p q f x a) (dx E p q f x b) =
      onChart k.val p (chartAt E p x) a b
    rw [(chartAt E p).left_inv hx,onChart_at w.val hq,onChart_at k.val hx,h]
    change w.val (f x) (dx E q (f x) id (f x) (dx E p q f x a))
      (Complex.I • dx E q (f x) id (f x) (dx E p q f x b)) =
      w.val (f x) (dx E x (f x) f x (dx E p x id x a))
        (dx E x (f x) f x (Complex.I • dx E p x id x b))
    rw [dx_complex hf (mem_chart_source E x) (mem_chart_source E (f x)),he a,he b]

private lemma openTest {P Z W : Type*} [TopologicalSpace P]
    [TopologicalSpace Z] [TopologicalSpace W] (f : P → Z → W)
    {K : Set Z} {V : Set W} (hK : IsCompact K) (hV : IsOpen V)
    (hc : ∀ p z, z ∈ K → ContinuousAt (fun t : P × Z => f t.1 t.2) (p,z)) :
    IsOpen {p | MapsTo (f p) K V} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  let A : Set (P × Z) := {t | f t.1 t.2 ∈ V}
  have ha : ({p} : Set P) ×ˢ K ⊆ interior A := by
    rintro ⟨q,z⟩ ⟨hq,hz⟩
    have e : q = p := hq
    subst q
    exact mem_interior_iff_mem_nhds.mpr ((hc p z hz) (hV.mem_nhds (hp hz)))
  obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior ha
  have hu : IsOpen u := by assumption
  have hpu : ({p} : Set P) ⊆ u := by assumption
  have hkv : K ⊆ v := by assumption
  refine mem_of_superset (hu.mem_nhds (hpu (Set.mem_singleton _))) ?_
  intro q hq z hz
  change (q,z) ∈ A
  exact interior_subset (h₅ (show (q,z) ∈ u ×ˢ v from ⟨hq,hkv hz⟩))

/-- Continuity from the scalar coefficient smooth topology to the full
atlas metric topology used by the compact transporter theorem. -/
theorem continuous_metricOf [FiniteDimensional ℝ E] (w0 : X → Bil E) :
    letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
    Continuous (fun w : ↥(H0 w0) => metricOf w) := by
  letI : TopologicalSpace ↥(H0 w0) := KahlerMetricRealization.smoothTopology (H0 w0)
  change @Continuous ↥(H0 w0) (SmoothMetric E X) _
    (TopologicalSpace.generateFrom (smoothSubbasis (E := E) (X := X)))
    (fun w : ↥(H0 w0) => metricOf w)
  apply continuous_generateFrom_iff.mpr
  intro S hS
  change S ∈ smoothSubbasis (E := E) (X := X) at hS
  obtain ⟨p,K,hK,hinside,h⟩ := hS
  let f := fun w : ↥(H0 w0) => testValue (metricOf w) p
  have hc := SmoothJetFamilies.joint_chart_evaluation w0 p f
    (fun w t ht => onChart_valid w.val p t.1 ht t.2.1 t.2.2)
  rcases h with ⟨V,hV,rfl⟩ | ⟨n,V,hV,rfl⟩
  · exact openTest f hK hV (fun w t ht => (hc w t (hinside t ht)).1)
  · exact openTest (fun w => iteratedFDeriv ℝ n (f w)) hK hV
      (fun w t ht => (hc w t (hinside t ht)).2 n)

end ComplexFiberBundle.Geometry.Mabuchi.KahlerTensorCharts

end
