import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalHiggsAction
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ConnectedActionPreservesKahlerClass
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.RealComplexDerivative
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic

noncomputable section
open Filter Set NonlinearHodge.PaperGeometry
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry.AssociatedHiggs
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open NzLean.NonlinearHarmonicMetrics.Lemma54
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (HolomorphicAction)

namespace ComplexFiberBundle.Geometry.HarmonicMetrics
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

universe u

private theorem centered_binary (M N R : ComplexManifold.{u})
    [FiniteDimensional ℂ M.model] [FiniteDimensional ℂ N.model] [FiniteDimensional ℂ R.model]
    (F : M.carrier → N.carrier → R.carrier)
    (h : MDifferentiable ((𝓘(ℂ,M.model)).prod 𝓘(ℂ,N.model)) 𝓘(ℂ,R.model)
      (fun p : M.carrier × N.carrier => F p.1 p.2)) :
    HolomorphicBinary M N R F := by
  refine ⟨h.continuous,?_⟩
  intro a b
  let m := fun p : M.model × N.model => F (decode M a p.1) (decode N b p.2)
  have hd : ∀ᶠ p in 𝓝 ((0 : M.model),(0 : N.model)), DifferentiableAt ℂ
      (pairChart M N R F a b) p := by
    have h₁ : Tendsto (fun p : M.model × N.model => decode M a p.1) (𝓝 (0,0)) (𝓝 a) :=
      (fromCenter_limit M a).comp continuousAt_fst
    have h₂ : Tendsto (fun p : M.model × N.model => decode N b p.2) (𝓝 (0,0)) (𝓝 b) :=
      (fromCenter_limit N b).comp continuousAt_snd
    have hm : Tendsto m (𝓝 (0,0)) (𝓝 (F a b)) :=
      (h.continuous.tendsto (a,b)).comp (h₁.prodMk_nhds h₂)
    have hM := (centeredTarget_open M a).mem_nhds (zero_mem_centeredTarget M a)
    have hN := (centeredTarget_open N b).mem_nhds (zero_mem_centeredTarget N b)
    filter_upwards [continuous_fst.continuousAt hM,continuous_snd.continuousAt hN,
      near_source R (F a b) hm] with p hp hq hr
    have d₁ := (decode_hol M hp).comp p
      (ContinuousLinearMap.fst ℂ M.model N.model).differentiableAt.mdifferentiableAt
    have d₂ := (decode_hol N hq).comp p
      (ContinuousLinearMap.snd ℂ M.model N.model).differentiableAt.mdifferentiableAt
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((encode_hol R hr).comp p ((h _).comp p (d₁.prodMk d₂)))
  obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp hd
  have ha' : AnalyticOnNhd ℂ (pairChart M N R F a b) U :=
    differentiableOn_analyticOnNhd ho (fun z hz => (hU hz).differentiableWithinAt)
  exact (ho.eventually_mem ha).mono fun z hz => (ha' z hz).contDiffAt

theorem holomorphic_product (G : ComplexManifold.{u}) [FiniteDimensional ℂ G.model]
    [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier] : HolomorphicProduct G := by
  apply centered_binary
  exact (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ∞)).mdifferentiable (by simp)

private theorem joint_complex {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    {R : A × B → B} {a : A} {b : B} (h : DifferentiableAt ℝ R (a,b))
    (hc : ∀ v, fderiv ℝ (fun s => R (s,b)) a (Complex.I • v) =
      Complex.I • fderiv ℝ (fun s => R (s,b)) a v)
    (hd : ∀ w, fderiv ℝ (fun t => R (a,t)) b (Complex.I • w) =
      Complex.I • fderiv ℝ (fun t => R (a,t)) b w) : DifferentiableAt ℂ R (a,b) := by
  apply differentiableAt_complex_of_real h
  rintro ⟨v,w⟩
  have h₁ (z : A) : fderiv ℝ (fun s => R (s,b)) a z = fderiv ℝ R (a,b) (z,0) := by
    have hm := (hasFDerivAt_id (𝕜 := ℝ) a).prodMk (hasFDerivAt_const b a)
    exact DFunLike.congr_fun (h.hasFDerivAt.comp a hm).fderiv z
  have h₂ (z : B) : fderiv ℝ (fun t => R (a,t)) b z = fderiv ℝ R (a,b) (0,z) := by
    have hm := (hasFDerivAt_const (𝕜 := ℝ) a b).prodMk (hasFDerivAt_id b)
    exact DFunLike.congr_fun (h.hasFDerivAt.comp b hm).fderiv z
  have h₃ (z : A) (t : B) : fderiv ℝ R (a,b) (z,t) =
      fderiv ℝ (fun s => R (s,b)) a z + fderiv ℝ (fun w => R (a,w)) b t := by
    rw [h₁,h₂,← map_add]
    simp
  change fderiv ℝ R (a,b) (Complex.I • v,Complex.I • w) = _
  rw [h₃,h₃,hc,hd,smul_add]

theorem mdifferentiable_action (G Y : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] [FiniteDimensional ℂ Y.model]
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier) :
    MDifferentiable ((𝓘(ℂ,G.model)).prod 𝓘(ℂ,Y.model)) 𝓘(ℂ,Y.model)
      (fun p : G.carrier × Y.carrier => p.1 • p.2) := by
  rintro ⟨a,b⟩
  have ha := mem_chart_source G.model a
  have hb := mem_chart_source Y.model b
  have hc : (chartAt G.model a).symm (chartAt G.model a a) •
      (chartAt Y.model b).symm (chartAt Y.model b b) ∈ (chartAt Y.model (a • b)).source := by
    rw [(chartAt G.model a).left_inv ha,(chartAt Y.model b).left_inv hb]
    exact mem_chart_source _ _
  obtain ⟨h,h₁,h₂⟩ := hol.2 a b (a • b) _ _
    ((chartAt G.model a).map_source ha) ((chartAt Y.model b).map_source hb) hc
  have hd := joint_complex (h.differentiableAt (by simp)) h₁ h₂
  rw [mdifferentiableAt_iff]
  exact ⟨hol.1.continuousAt,hd.differentiableWithinAt⟩

theorem holomorphic_action_ops (G Y : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] [FiniteDimensional ℂ Y.model]
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier) :
    HolomorphicActionOps G Y :=
  centered_binary G Y Y (fun g y => g • y) (mdifferentiable_action G Y hol)

theorem holomorphic_action_charts (G Y : ComplexManifold.{u})
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model] [FiniteDimensional ℂ G.model]
    [NormedSpace ℝ Y.model] [IsScalarTower ℝ ℂ Y.model] [FiniteDimensional ℂ Y.model]
    [Group G.carrier] [MulAction G.carrier Y.carrier]
    (hol : HolomorphicAction G.model Y.model G.carrier Y.carrier)
    (x : G.carrier) (y c : Y.carrier) (h : x • y ∈ (chartAt Y.model c).source) :
    (∀ᶠ z in 𝓝 (chartAt G.model x x,chartAt Y.model y y),
      (chartAt G.model x).symm z.1 • (chartAt Y.model y).symm z.2 ∈ (chartAt Y.model c).source) ∧
    ContDiffAt ℂ ∞ (fun z : G.model × Y.model => chartAt Y.model c
      ((chartAt G.model x).symm z.1 • (chartAt Y.model y).symm z.2))
      (chartAt G.model x x,chartAt Y.model y y) := by
  let a := chartAt G.model x
  let b := chartAt Y.model y
  let d := chartAt Y.model c
  let p := (a x,b y)
  let R := fun z : G.model × Y.model => d (a.symm z.1 • b.symm z.2)
  have hx := mem_chart_source G.model x
  have hy := mem_chart_source Y.model y
  have ht : ContinuousAt (fun z : G.model × Y.model => (a.symm z.1,b.symm z.2)) p :=
    ((a.continuousAt_symm (a.map_source hx)).comp
      (f := Prod.fst) (x := p) continuousAt_fst).prodMk
      ((b.continuousAt_symm (b.map_source hy)).comp
        (f := Prod.snd) (x := p) continuousAt_snd)
  have he : ∀ᶠ z in 𝓝 p, a.symm z.1 • b.symm z.2 ∈ d.source := by
    apply (hol.1.continuousAt.comp ht).eventually
    apply d.open_source.eventually_mem
    change a.symm (a x) • b.symm (b y) ∈ d.source
    rw [a.left_inv hx,b.left_inv hy]
    exact h
  refine ⟨he,?_⟩
  have hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ R z := by
    filter_upwards [he,continuous_fst.continuousAt (a.open_target.mem_nhds (a.map_source hx)),
      continuous_snd.continuousAt (b.open_target.mem_nhds (b.map_source hy))] with z hz hz₁ hz₂
    obtain ⟨h₀,h₁,h₂⟩ := hol.2 x y c z.1 z.2 hz₁ hz₂ hz
    exact joint_complex (h₀.differentiableAt (by simp)) h₁ h₂
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp hd
  let _ : CompleteSpace Y.model := FiniteDimensional.completeSpace ℂ Y.model
  have hr : AnalyticAt ℂ R p :=
    differentiableOn_analyticOnNhd ho
      (fun z hz => (show DifferentiableAt ℂ R z from hU hz).differentiableWithinAt) p hp
  exact hr.contDiffAt

end ComplexFiberBundle.Geometry.HarmonicMetrics
