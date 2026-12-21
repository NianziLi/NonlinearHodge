import NonlinearBKNMorphism.Geometry.KahlerFibrations.SubgroupRightVelocity
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedCartanProduct
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CompactPolarizedStabilizer
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HolomorphicStripLimit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.GeneralExponentialChart

noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.Mabuchi.Orbit.FixedMetric
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.NonlinearHarmonicMetrics.CartanAdjointWeightFlow
open NzLean.NonlinearHarmonicMetrics.CartanProductDifferentialRank
open ComplexFiberBundle.Algebra.LieGroups
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "I₀" => Icc (0:ℝ) 1
open private pullCoefficient from NonlinearBKNMorphism.Geometry.Mabuchi.CompactOrbitStabilizer

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- The subgroup in a Lie presentation of the full polarized group. -/
def polarizedStabilizer (A : PolarizedAction L (complexFrame G)) (u : Forms n Y) :
    Subgroup G.carrier where
  carrier := {g | pull (A.act g) u = u}
  one_mem' := by rw [Set.mem_ofPred,show A.act 1 = 1 from bihol_ext A.one,pull_one]
  mul_mem' := by
    intro a b ha hb
    change pull (A.act a) u = u at ha
    change pull (A.act b) u = u at hb
    rw [Set.mem_ofPred,show A.act (a*b) = A.act a * A.act b from bihol_ext (A.mul a b),
      pull_mul,ha,hb]
  inv_mem' := by
    intro a ha
    have he : A.act (1 : G.carrier) = 1 := bihol_ext A.one
    have h : A.act a * A.act a⁻¹ = 1 := by
      rw [←show A.act (a*a⁻¹) = A.act a * A.act a⁻¹ from bihol_ext (A.mul a a⁻¹),
        mul_inv_cancel,he]
    have h' := congrArg (fun g => pull g u) h
    change pull (A.act a) u = u at ha
    change pull (A.act a * A.act a⁻¹) u = pull 1 u at h'
    rw [pull_mul,ha,pull_one] at h'
    exact h'

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y] in
theorem closedInLieGroup (A : PolarizedAction L (complexFrame G)) (ho : Kahler om) :
    IsClosed (polarizedStabilizer A om : Set G.carrier) := by
  apply isClosed_of_closure_subset
  intro g hg
  change pull (A.act g) om = om
  funext c x
  by_cases hx : x ∈ c.dom
  · have hc : Continuous (fun a => pull (A.act a) om c x) :=
      continuous_iff_continuousAt.mpr fun a => pullCoefficient A.act A.cont ho c a x hx
    have hs := isClosed_eq hc (continuous_const (y := om c x))
    exact closure_minimal (s := (polarizedStabilizer A om : Set G.carrier))
      (fun _ h => congrFun (congrFun h c) x) hs hg
  · exact ((ho.1 (move (A.act g) c)).2.1 x hx).trans ((ho.1 c).2.1 x hx).symm

theorem compactInLieGroup (A : PolarizedAction L (complexFrame G)) (ho : Kahler om)
    (hL : InChernClass L om) : IsCompact (polarizedStabilizer A om : Set G.carrier) := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let : LocallyCompactSpace G.carrier := ChartedSpace.locallyCompactSpace G.model G.carrier
  let K := polarizedStabilizer A om
  have hc : IsClosed (K : Set G.carrier) := closedInLieGroup A ho
  let _ : SigmaCompactSpace K := hc.sigmaCompactSpace
  let a : K → Bihol n Y := fun k => A.act (k : G.carrier)
  have hs (b : Bihol n Y) : Stabilizes L om b ↔ ∃ k : K, ∀ y, (a k).e y = b.e y := by
    constructor
    · rintro ⟨he,hb⟩
      obtain ⟨g,hg⟩ := (A.image b).mp hb
      have h : pull (A.act g) om = om := by rw [bihol_ext hg,he]
      exact ⟨⟨g,h⟩,hg⟩
    · rintro ⟨k,hk⟩
      rw [←bihol_ext hk]
      exact ⟨k.property,A.lift _⟩
  apply isCompact_iff_compactSpace.mpr
  exact (stabilizerPresentation ho hL a A.one (fun j k => A.mul _ _)
    (A.cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun _ _ h => Subtype.ext (A.faithful h)) hs).1

omit [CompactSpace Y] [T2Space Y] in
private lemma observeExp (A : PolarizedAction L (complexFrame G))
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
    let Z := fun v : G.model => reader p ((A.act (c.exp v)).e (p.param x))
    ContDiffAt ℝ ∞ Z 0 ∧ ∀ v, fderiv ℝ Z 0 v = patchField (A.rho v) p x := by
  let C := complexFrame G
  let e := chartAt G.model (1 : G.carrier)
  let H := fun z => C.read (c.exp z)
  have h0 : H 0 = 0 := by simp only [H,c.exp_zero,C.read_one]
  have he : 1 ∈ e.source := mem_chart_source _ _
  have hlim : Tendsto c.exp (𝓝 0) (𝓝 1) := by
    rw [← c.exp_zero]
    exact hol.continuous.tendsto _
  have ds : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (e ∘ c.exp) z := by
    filter_upwards [hlim.eventually (e.open_source.mem_nhds he)] with z hz
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,G.model)) (1 : G.carrier)).mdifferentiableAt hz).comp z (hol z))
  have sm : ContDiffAt ℝ ∞ (e ∘ c.exp) 0 :=
    NonlinearHodge.PaperGeometry.MultiComplexRegularity.contDiffAt_of_eventually_differentiableAt ds
  have dH : HasFDerivAt H (ContinuousLinearMap.id ℝ G.model) 0 := by
    have de : fderiv ℂ (e ∘ c.exp) 0 = ContinuousLinearMap.id ℂ G.model := by
      apply ContinuousLinearMap.ext
      intro v
      have h := hd v
      rw [chartD,mfderiv,ite_eq_left (hol 0)] at h
      change fderivWithin ℂ (chartAt G.model (c.exp 0) ∘ c.exp ∘
        (chartAt G.model (0 : G.model)).symm) (range (id : G.model → G.model))
        (chartAt G.model (0 : G.model) 0) v = v at h
      rw [Set.range_id,fderivWithin_univ,c.exp_zero] at h
      exact h
    have d := ds.self_of_nhds.hasFDerivAt
    rw [de] at d
    exact (d.restrictScalars ℝ).sub_const (e 1)
  let P := fun z => reader p ((A.act (C.pt z)).e (p.param x))
  have sp : ContDiffAt ℝ ∞ P 0 :=
    ((A.eval_reg p x hx).restrict_scalars ℝ).comp (f := fun z => (z,x))
      0 (contDiffAt_id.prodMk contDiffAt_const)
  have hEq : (fun v => reader p ((A.act (c.exp v)).e (p.param x))) =ᶠ[𝓝 0] P ∘ H := by
    filter_upwards [hlim.eventually C.pt_read] with v hv
    simp only [P,H,Function.comp_apply,hv]
  have sp' : ContDiffAt ℝ ∞ P (H 0) := h0.symm ▸ sp
  refine ⟨(sp'.comp 0 (show ContDiffAt ℝ ∞ H 0 from sm.sub contDiffAt_const)).congr_of_eventuallyEq hEq,
    fun v => ?_⟩
  have h := (sp'.differentiableAt (by simp)).hasFDerivAt.comp 0 dH
  rw [hEq.fderiv_eq,h.fderiv,h0]
  exact A.rho_tangent p x hx v

/-- Recover a stabilizer direction directly from its action on the manifold.
No Lie group structure on the stabilizer is assumed. -/
theorem recoverStabilizer (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp)
    {b : ℝ → Bihol n Y} (b0 : ∀ y, (b 0).e y = y)
    (bc : ∀ y, ContinuousWithinAt (fun t => (b t).e y) I₀ 0)
    (bs : ∀ t ∈ I₀, Stabilizes L om (b t)) (V : Patch n Y → Coord n → Coord n)
    (bv : ∀ p : Patch n Y, ∀ x ∈ p.dom, HasDerivWithinAt
      (fun t => reader p ((b t).e (p.param x))) (V p x) I₀ 0) :
    ∃ u ∈ c.realLie (polarizedStabilizer A om),
      ∀ p : Patch n Y, ∀ x ∈ p.dom, patchField (A.rho u) p x = V p x := by
  classical
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let K := polarizedStabilizer A om
  have hK : IsCompact (K : Set G.carrier) := compactInLieGroup A ho hL
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ _
  have hj (t : ℝ) : ∃ k : K, t ∈ I₀ → ∀ y, (A.act k.val).e y = (b t).e y := by
    by_cases ht : t ∈ I₀
    · obtain ⟨g,hg⟩ := (A.image _).mp (bs t ht).2
      have hh : pull (A.act g) om = om := by rw [bihol_ext hg,(bs t ht).1]
      exact ⟨⟨g,hh⟩,fun _ => hg⟩
    exact ⟨1,fun h => (ht h).elim⟩
  choose j ev using hj
  have h0 : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have jo : (j 0).val = 1 :=
    A.faithful (funext fun y => (ev 0 h0 y).trans ((b0 y).trans (A.one y).symm))
  let obs : K → Y → Y := fun k y => (A.act k.val).e y
  have hcont : Continuous obs := continuous_pi fun y =>
    A.cont.comp (continuous_subtype_val.prodMk continuous_const)
  have he := hcont.isClosedEmbedding (show Function.Injective obs from
    fun _ _ h => Subtype.ext (A.faithful h))
  have jt : Tendsto (fun t => (j t).val) (𝓝[I₀] 0) (𝓝 (1 : G.carrier)) := by
    have hs : Tendsto j (𝓝[I₀] 0) (𝓝 1) := by
      apply he.isEmbedding.isInducing.tendsto_nhds_iff.mpr
      apply tendsto_pi_nhds.mpr
      intro y
      have ht : Tendsto (fun t => (b t).e y) (𝓝[I₀] 0) (𝓝 (obs 1 y)) := by
        rw [show obs 1 y = (b 0).e y from (A.one y).trans (b0 y).symm]
        exact bc y
      exact ht.congr' (eventually_mem_nhdsWithin.mono fun t h => (ev t h y).symm)
    exact (continuous_subtype_val.tendsto _).comp hs
  let z := fun t => c.exp.symm (j t).val
  have hz : c.exp.symm (1 : G.carrier) = 0 := by
    simpa only [c.exp_zero] using c.exp.left_inv c.zero_mem
  have he1 : (1 : G.carrier) ∈ c.exp.target := by
    simpa only [c.exp_zero] using c.exp.map_source c.zero_mem
  have z0 : z 0 = 0 := by unfold z; rw [jo,hz]
  have zt : Tendsto z (𝓝[I₀] 0) (𝓝 0) := by
    rw [←hz]
    exact (c.exp.symm.continuousAt he1).tendsto.comp jt
  let P := fun (p : Patch n Y) x v => reader p ((A.act (c.exp v)).e (p.param x))
  have hv (p : Patch n Y) (x : Coord n) (hx : x ∈ p.dom) :
      HasDerivWithinAt (P p x ∘ z) (V p x) I₀ 0 := by
    refine (bv p x hx).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin,
        jt.eventually (c.exp.open_target.mem_nhds he1)] with t ht h'
      change reader p ((A.act (c.exp (c.exp.symm (j t).val))).e (p.param x)) = _
      rw [c.exp.right_inv h',ev t ht]
    · rw [Function.comp_apply,z0]
      unfold P
      rw [c.exp_zero,A.one,b0]
  let U : (Σ p : Patch n Y, p.dom) → G.model → Coord n := fun q => P q.1 q.2.val
  have sep (u) (h : ∀ q, fderiv ℝ (U q) 0 u = 0) : u = 0 := by
    apply A.injective
    rw [map_zero]
    apply patch_ext
    intro p x hx
    rw [←(observeExp A c hd hol p x hx).2 u]
    refine (h ⟨p,x,hx⟩).trans ?_
    unfold patchField
    exact (map_zero _).symm
  have dz := derivative_of_samples U
    (fun q => (observeExp A c hd hol q.1 q.2.val q.2.property).1)
    sep z0 zt (fun q => (hv q.1 q.2.val q.2.property).differentiableWithinAt)
  refine ⟨derivWithin z I₀ 0,subgroupRightVelocity c K hK (fun t => (j t).val) jo jt
    (fun t => (j t).property) _ dz.hasDerivWithinAt,?_⟩
  intro p x hx
  have hg : HasFDerivAt (P p x) (fderiv ℝ (P p x) 0) (z 0) := by
    rw [z0]
    exact ((observeExp A c hd hol p x hx).1.differentiableAt (by simp)).hasFDerivAt
  rw [←(observeExp A c hd hol p x hx).2]
  exact (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _
    (hg.comp_hasDerivWithinAt 0 dz.hasDerivWithinAt) (hv p x hx)

open private pull_identity pull_composition orbit_velocity
  from NonlinearBKNMorphism.Geometry.KahlerFibrations.MatsushimaActionSplit

/-- Spanning in the exponential chart of the complex group, without choosing
or assuming any manifold structure on the subgroup of isometries. -/
theorem stabilizerSpans (A : PolarizedAction L (complexFrame G))
    (ho : Kahler om) (hL : InChernClass L om)
    (hc : ∃ r : ℝ, ∀ p : Patch n Y, ∀ x ∈ p.dom, CscK.scalar (om p) x = r)
    (c : ExpChart G.carrier G.model)
    (hd : ∀ X, chartD G.model G.model c.exp 0 X = X)
    (hol : MDifferentiable 𝓘(ℂ,G.model) 𝓘(ℂ,G.model) c.exp) :
    letI : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
    let D := compactLie c (polarizedStabilizer A om) (compactInLieGroup A ho hL)
    D ⊔ imaginary D = ⊤ := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  let D := compactLie c (polarizedStabilizer A om) (compactInLieGroup A ho hL)
  apply top_unique
  intro Z _
  obtain ⟨g,hg,hgc,ht⟩ := A.orbit_transport ho hL hc Z
  obtain ⟨a,W,ha,ca,ht,hW,hw⟩ := ht
  have h0 : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have hpull : pull (g 0) om = om := pull_identity hg.zero
  rw [hpull] at hW
  obtain ⟨F,hF,hk⟩ := hW
  obtain ⟨v,hvD,hv'⟩ := recoverStabilizer A ho hL c hd hol (b := F.φ) F.zero
    (fun y => (F.continuous_curve y).continuousWithinAt)
    (fun t _ => hk t) F.W (fun p _ hx => (motion_derivative F p hx).hasDerivWithinAt)
  have hv : A.rho v = W := patch_ext fun p x hx => (hv' p x hx).trans (hF p x hx)
  let b := fun t => composition (g t) (a t)
  have hz (y) : (b 0).e y = y := (hg.zero _).trans (ha _)
  have hb (y) : ContinuousOn (fun t => (b t).e y) I₀ :=
    hgc.comp (f := fun t => (t,(a t).e y)) (continuousOn_id.prodMk (ca y))
      (fun _ ht => ⟨ht,mem_univ _⟩)
  have hs (t) (t' : t ∈ I₀) : Stabilizes L om (b t) := by
    obtain ⟨_,hg'⟩ := hg.lift t t'
    obtain ⟨hk,_,ha'⟩ := ht t t'
    exact ⟨(pull_composition (g t) (a t)).trans (hk.trans hpull),compose_lifts hg' ha'⟩
  obtain ⟨u,huD,hu⟩ := recoverStabilizer A ho hL c hd hol (b := b) hz (fun y => hb y 0 h0)
    hs _ (orbit_velocity hg ha (fun y => ca y 0 h0) hw)
  refine Submodule.mem_sup.mpr ⟨u,huD,Complex.I • (-v),⟨-v,D.neg_mem hvD,rfl⟩,A.injective ?_⟩
  rw [map_add,map_smul]
  apply patch_ext
  intro p x hx
  rw [patch_add,hu p x hx,patch_csmul,map_neg,hv]
  have hn : patchField (-W) p x = -patchField W p x := by
    unfold patchField
    exact map_neg _ _
  rw [hn,smul_neg,add_neg_cancel_right]


end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
