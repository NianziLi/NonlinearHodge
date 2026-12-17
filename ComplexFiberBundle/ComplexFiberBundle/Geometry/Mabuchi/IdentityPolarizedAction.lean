import ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedGroupReductivity

/-!
Restrict the polarized group action to the identity component.
The centred joint holomorphicity of the polarized action suffices for
the arbitrary product charts used by the harmonic map construction.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {L : LineAtlas n Y ι}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier]
  [IsTopologicalGroup G.carrier]

/-- The given action with the acting group restricted to its identity component. -/
abbrev identityAction (A : PolarizedAction L (complexFrame G)) :
    MulAction (identityManifold G).carrier Y where
  smul g y := (A.act (Subtype.val g)).e y
  one_smul := A.one
  mul_smul g h y := A.mul (Subtype.val g) (Subtype.val h) y

theorem identityFaithful (A : PolarizedAction L (complexFrame G)) :
    letI := identityAction A
    FaithfulSMul (identityManifold G).carrier Y := by
  let _ := identityAction A
  constructor
  intro a b h
  exact Subtype.ext (A.faithful (funext h))

variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]

omit [IsTopologicalGroup G.carrier] in
/-- Recenter the group variable by right translation, absorbing the base
group element into the point variable. This applies to arbitrary
holomorphic parameters in both factors. -/
private theorem jointEvaluationAt (A : PolarizedAction L (complexFrame G))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → G.carrier) (w : V → Y) (x : V)
    (hf : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,G.model) f x)
    (hw : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,Coord n) w x) :
    MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,Coord n) (fun v => (A.act (f v)).e (w v)) x := by
  let C := complexFrame G
  let y (v : V) := (A.act (f x)).e (w v)
  let a (v : V) := f v * (f x)⁻¹
  have ax : a x = 1 := mul_inv_cancel _
  have hy : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,Coord n) y x :=
    ((A.act (f x)).hol _).comp x hw
  have ha : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,G.model) a x :=
    (show MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
      (fun g : G.carrier => g * (f x)⁻¹) (f x) from mdifferentiableAt_mul_right).comp x hf
  have hr : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) C.read (a x) := by
    rw [ax]
    let e := chartAt G.model (1 : G.carrier)
    have d : MDifferentiableAt 𝓘(ℂ,G.model) 𝓘(ℂ,G.model)
        (fun z : G.model => z - e 1) (e 1) :=
      mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.sub_const _)
    exact d.comp 1 ((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt
      (mem_chart_source _ _))
  obtain ⟨p,hp⟩ := patchCover (n := n) (y x)
  have hxy : y x ∈ chartSet p := hp
  have hx := readSpec p hxy
  let j := fun v => (C.read (a v),reader p (y v))
  have dj : DifferentiableAt ℂ j x :=
    (mdifferentiableAt_iff_differentiableAt.mp (hr.comp x ha)).prodMk
      (mdifferentiableAt_iff_differentiableAt.mp (hx.2.2.comp x hy))
  have ej : j x = (0,reader p (y x)) := by
    dsimp only [j]
    rw [ax,C.read_one]
  have d : DifferentiableAt ℂ (A.eval p) (j x) := by
    rw [ej]
    exact (A.eval_reg p _ hx.1).differentiableAt (by simp)
  have hmem : (A.eval p ∘ j) x ∈ p.dom := by
    rw [Function.comp_apply,ej,A.eval_zero p _ hx.1]
    exact hx.1
  have ht : Tendsto a (𝓝 x) (𝓝 1) := ax ▸ ha.continuousAt.tendsto
  have hl : Tendsto (fun v => (A.act (f v)).e (w v)) (𝓝 x) (𝓝 (y x)) :=
    (A.cont.tendsto (f x,w x)).comp (hf.continuousAt.tendsto.prodMk_nhds hw.continuousAt.tendsto)
  apply ((p.hol _ hmem).comp x
    (mdifferentiableAt_iff_differentiableAt.mpr (d.comp x dj))).congr_of_eventuallyEq
  filter_upwards [ht.eventually C.pt_read,
    hy.continuousAt.tendsto.eventually (p.openImage.mem_nhds hxy),
    hl.eventually (p.openImage.mem_nhds hxy)] with v hv hvp hvz
  change (A.act (f v)).e (w v) =
    p.param (reader p ((A.act (C.pt (C.read (a v)))).e (p.param (reader p (y v)))))
  rw [show C.pt (C.read (a v)) = a v from hv,(readSpec p hvp).2.1]
  have eq : (A.act (a v)).e (y v) = (A.act (f v)).e (w v) := by
    unfold y a
    rw [← A.mul,inv_mul_cancel_right]
  rw [eq]
  exact (readSpec p hvz).2.1.symm

private theorem realDerivative_complex {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : E → Coord n} {x : E} (d : DifferentiableAt ℂ f x) (v : E) :
    fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v := by
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact map_smul (fderiv ℂ f x) Complex.I v

/-- Arbitrary product charts have smooth joint representatives and
complex-linear partial differentials in the two variables. -/
theorem identityHolomorphic (A : PolarizedAction L (complexFrame G)) :
    letI := identityAction A
    HolomorphicAction G.model (Coord n) (identityManifold G).carrier Y := by
  let _ := identityAction A
  have ha : Continuous (fun q : (identityManifold G).carrier × Y => q.1 • q.2) :=
    A.cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨ha,?_⟩
  intro a b c u z hu hz hc
  let e := chartAt G.model a
  let p := chartAt (Coord n) b
  let q := chartAt (Coord n) c
  let k (t : G.model × Coord n) := e.symm t.1 • p.symm t.2
  let F := q ∘ k
  have hk : ContinuousAt k (u,z) :=
    ha.continuousAt.comp (((e.symm.continuousAt hu).comp continuousAt_fst).prodMk_nhds
      ((p.symm.continuousAt hz).comp continuousAt_snd))
  have df : ∀ᶠ t in 𝓝 (u,z), DifferentiableAt ℂ F t := by
    filter_upwards [(continuous_fst.tendsto (u,z)).eventually (e.open_target.mem_nhds hu),
      (continuous_snd.tendsto (u,z)).eventually (p.open_target.mem_nhds hz),
      hk.tendsto.eventually (q.open_source.mem_nhds hc)] with t ht ht' htk
    have de := (mdifferentiable_chart (I := 𝓘(ℂ,G.model)) a).mdifferentiableAt_symm ht
    have dp := (mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) b).mdifferentiableAt_symm ht'
    have dg := ((identity_contMDiff G _).mdifferentiableAt (by simp)).comp t.1 de
    have d₁ : MDifferentiableAt 𝓘(ℂ,G.model × Coord n) 𝓘(ℂ,G.model) Prod.fst t :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_fst
    have d₂ : MDifferentiableAt 𝓘(ℂ,G.model × Coord n) 𝓘(ℂ,Coord n) Prod.snd t :=
      mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
    have dk : MDifferentiableAt 𝓘(ℂ,G.model × Coord n) 𝓘(ℂ,Coord n) k t :=
      jointEvaluationAt A _ _ t (dg.comp t d₁) (dp.comp t d₂)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,Coord n)) c).mdifferentiableAt htk).comp t dk)
  have d := df.self_of_nhds
  have d₁ : DifferentiableAt ℂ (fun s => F (s,z)) u :=
    d.comp (f := fun s => (s,z)) u (differentiableAt_id.prodMk (differentiableAt_const z))
  have d₂ : DifferentiableAt ℂ (fun w => F (u,w)) z :=
    d.comp (f := fun w => (u,w)) z ((differentiableAt_const u).prodMk differentiableAt_id)
  exact ⟨MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt df,
    realDerivative_complex d₁,realDerivative_complex d₂⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
