import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitSlice
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Holomorphic orbit charts on a configuration manifold -/

noncomputable section

set_option quotPrecheck false

open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {Q M E U V : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : M → Prop} [MulAction Q (Subtype solution)]

local notation "Orbit" => MulAction.orbitRel.Quotient Q (Subtype solution)
local notation "mk" => orbitMk (G := Q) (X := Subtype solution)

/-- A quotient chart with a slice representative and a label on ambient
configurations. The label represents the chart on solutions near the
slice. -/
structure ManifoldOrbitChart (n : WithTop ℕ∞) (Q : Type*) [Group Q]
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (solution : M → Prop) [MulAction Q (Subtype solution)]
    (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U] where
  chart : OpenPartialHomeomorph (MulAction.orbitRel.Quotient Q (Subtype solution)) U
  lift : U → Subtype solution
  label : M → U
  represents (u : U) : u ∈ chart.target → orbitMk (G := Q) (lift u) = chart.symm u
  lift_smooth (u : U) : u ∈ chart.target → ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (Subtype.val ∘ lift) u
  label_smooth (u : U) : u ∈ chart.target → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n label (lift u : M)
  label_germ (u : U) : u ∈ chart.target →
    ∀ᶠ z in 𝓝 (lift u), chart (orbitMk (G := Q) z) = label (z : M)

variable {n : WithTop ℕ∞}
  (P : ManifoldOrbitChart (E := E) n Q solution U) (P' : ManifoldOrbitChart (E := E) n Q solution V)
  (act : Q → M → M)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) x)

include acts hol in
/-- A single transporter at the point of overlap gives a formula on a
neighborhood. Its variation with the point is unnecessary. -/
theorem ManifoldOrbitChart.transition_contDiffAt {u : U} (hu : u ∈ P.chart.target)
    (hov : P.chart.symm u ∈ P'.chart.source) :
    ContDiffAt ℂ n (P'.chart ∘ P.chart.symm) u := by
  let v := P'.chart (P.chart.symm u)
  have hv : v ∈ P'.chart.target := P'.chart.map_source hov
  let x := P.lift u
  let y := P'.lift v
  have orbits : mk y = mk x :=
    (P'.represents v hv).trans ((P'.chart.left_inv hov).trans (P.represents u hu).symm)
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' orbits))
  change g • x = y at hg
  have smooth : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (fun w => (g • P.lift w : Subtype solution).val) u := by
    simp only [acts]
    exact (hol g x).comp u (P.lift_smooth u hu)
  have labelSmooth : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,V) n (fun w => P'.label (g • P.lift w : Subtype solution).val) u :=
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V) n P'.label ((g • x : Subtype solution) : M) from hg.symm ▸
      P'.label_smooth v hv).comp u smooth
  apply labelSmooth.contDiffAt.congr_of_eventuallyEq
  have close : Tendsto (fun w => g • P.lift w) (𝓝 u) (𝓝 y) := by
    rw [← hg]
    exact tendsto_subtype_rng.2 smooth.continuousAt
  filter_upwards [P.chart.open_target.mem_nhds hu, close.eventually (P'.label_germ v hv)]
    with w hw hw'
  change P'.chart (P.chart.symm w) = P'.label ((g • P.lift w : Subtype solution) : M)
  rw [← P.represents w hw, ← orbitMk_eq_of_smul (rfl : g • P.lift w = g • P.lift w)]
  exact hw'

/-- The charts of a covering family use the quotient topology. -/
def manifoldOrbitChartedSpace
    (charts : Orbit → ManifoldOrbitChart (E := E) n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source) :
    ChartedSpace U Orbit where
  atlas := range fun q => (charts q).chart
  chartAt q := (charts q).chart
  mem_chart_source := cover
  chart_mem_atlas q := mem_range_self q

include acts hol in
/-- A covering family of regular slices gives the complex structure on
the orbit quotient. -/
theorem manifoldOrbit_isManifold
    (charts : Orbit → ManifoldOrbitChart (E := E) n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source) :
    letI := manifoldOrbitChartedSpace charts cover
    IsManifold 𝓘(ℂ,U) n Orbit := by
  letI := manifoldOrbitChartedSpace charts cover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
  let A := charts p
  let B := charts q
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,range_id,inter_univ]
  intro u hu
  rw [OpenPartialHomeomorph.trans_source] at hu
  exact (A.transition_contDiffAt B act acts hol hu.1 hu.2).contDiffWithinAt

section OfSolutionProduct

variable {G : Type*} [TopologicalSpace G] [Zero G]
  [TopologicalSpace Q] [ProperSMul Q (Subtype solution)]

/-- Shrink the topological orbit chart to a slice window on which both
maps are holomorphic and the ambient label describes the quotient on a
neighborhood of every point of the slice. -/
theorem SolutionProductGerm.exists_manifold_orbit_chart
    {act₀ : G × M → M} {x : M}
    (P : SolutionProductGerm (U := U) act₀ solution x) (hx : solution x)
    (sectionHol : ∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n P.sectionMap u)
    (labelHol : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => (P.coordinates z).2) z)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : M)))
    (freeAt : ∀ g : Q, g • (⟨x,hx⟩ : Subtype solution) = ⟨x,hx⟩ → g = 1) :
    ∃ C : ManifoldOrbitChart (E := E) n Q solution U, mk ⟨x,hx⟩ ∈ C.chart.source := by
  let x₀ : Subtype solution := ⟨x,hx⟩
  obtain ⟨S,A,hS,hzero,hA,center,solved,e,rep,labels⟩ :=
    P.exists_regular_orbit_chart hx groupChart one_mem chart_one identity compatible freeAt
  letI : Nonempty S := ⟨⟨0,hzero⟩⟩
  letI : Nonempty A := ⟨⟨mk x₀,center⟩⟩
  let vS : S → U := Subtype.val
  let vA : A → Orbit := Subtype.val
  let embS := hS.isOpenEmbedding_subtypeVal
  let embA := hA.isOpenEmbedding_subtypeVal
  let iS := embS.toOpenPartialHomeomorph vS
  let iA := embA.toOpenPartialHomeomorph vA
  let c₀ := (iS.symm.trans e.toOpenPartialHomeomorph).trans iA
  have cSource : c₀.source = S := by
    simp [c₀,iS,iA,vS]
  have cForward (u : S) : c₀ u = (e u : Orbit) := by
    change vA (e (iS.symm (vS u))) = _
    rw [embS.toOpenPartialHomeomorph_left_inv]
  have cBackward (q : A) : c₀.symm q = (e.symm q : U) := by
    change vS (e.symm (iA.symm (vA q))) = _
    rw [embA.toOpenPartialHomeomorph_left_inv]
  classical
  let lift : U → Subtype solution := fun u =>
    if hu : u ∈ S then ⟨P.sectionMap u,solved u hu⟩ else x₀
  have liftVal {u : U} (hu : u ∈ S) : (lift u).val = P.sectionMap u := by simp [lift,hu]
  have liftZero : lift 0 = x₀ := Subtype.ext ((liftVal hzero).trans P.section_at)
  have sectionGerm {u : U} (hu : u ∈ S) : Subtype.val ∘ lift =ᶠ[𝓝 u] P.sectionMap :=
    (show ∀ᶠ v in 𝓝 u, v ∈ S from hS.mem_nhds hu).mono fun _ hv => liftVal hv
  have liftAt : Tendsto lift (𝓝 (0 : U)) (𝓝 x₀) := by
    rw [← liftZero]
    exact tendsto_subtype_rng.2 (sectionHol.self_of_nhds.continuousAt.congr_of_eventuallyEq
      (sectionGerm hzero))
  let label : M → U := fun z => (P.coordinates z).2
  have labelNear : ∀ᶠ z in 𝓝 x₀, c₀.symm (mk z) = label (z : M) := by
    filter_upwards [labels] with z hz
    obtain ⟨hq,hq'⟩ := hz
    exact (cBackward ⟨mk z,hq⟩).trans hq'
  have good : ∀ᶠ u in 𝓝 (0 : U), u ∈ S ∧
      ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n P.sectionMap u ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n label (lift u : M) ∧
      ∀ᶠ z in 𝓝 (lift u), c₀.symm (mk z) = label (z : M) := by
    have nearLabel := (continuous_subtype_val.continuousAt.tendsto.comp liftAt).eventually
      labelHol
    filter_upwards [hS.mem_nhds hzero, sectionHol, nearLabel,
      liftAt.eventually (eventually_eventually_nhds.mpr labelNear)] with u hs hsection hlab hgerm
    exact ⟨hs,hsection,hlab,hgerm⟩
  obtain ⟨W,hW,openW,zeroW⟩ := eventually_nhds_iff.1 good
  let chart := (c₀.restrOpen W openW).symm
  have target : chart.target = S ∩ W := (OpenPartialHomeomorph.restrOpen_source c₀ W openW).trans
    (congrArg (fun T => T ∩ W) cSource)
  let C : ManifoldOrbitChart (E := E) n Q solution U := {
    chart := chart
    lift := lift
    label := label
    represents := by
      intro u hu
      rw [target] at hu
      change mk (lift u) = c₀ u
      rw [cForward (⟨u,hu.1⟩ : S),rep]
      exact congrArg mk (Subtype.ext (liftVal hu.1))
    lift_smooth := by
      intro u hu
      rw [target] at hu
      exact (hW u hu.2).2.1.congr_of_eventuallyEq (sectionGerm hu.1)
    label_smooth := fun u hu => (hW u ((show u ∈ S ∩ W from target ▸ hu).2)).2.2.1
    label_germ := fun u hu => (hW u ((show u ∈ S ∩ W from target ▸ hu).2)).2.2.2 }
  have h0 : (0 : U) ∈ C.chart.target := by
    change (0 : U) ∈ chart.target
    rw [target]
    exact ⟨hzero,zeroW⟩
  have origin : mk x₀ = C.chart.symm 0 := liftZero ▸ C.represents 0 h0
  exact ⟨C,origin ▸ C.chart.map_target h0⟩

include acts hol in
/-- A proper free action with holomorphic local solution products has a
complex atlas on its orbit quotient in the existing quotient topology. -/
theorem exists_manifoldOrbit_isManifold
    (act₀ : G × M → M)
    (products : ∀ x : Subtype solution, SolutionProductGerm (U := U) act₀ solution x.val)
    (sectionHol : ∀ x, ∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (products x).sectionMap u)
    (labelHol : ∀ x, ∀ᶠ z in 𝓝 x.val,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => ((products x).coordinates z).2) z)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : M)))
    (free : ∀ (x : Subtype solution) (g : Q), g • x = x → g = 1) :
    ∃ charts : Orbit → ManifoldOrbitChart (E := E) n Q solution U,
      ∃ cover : ∀ q, q ∈ (charts q).chart.source,
        letI := manifoldOrbitChartedSpace charts cover
        IsManifold 𝓘(ℂ,U) n Orbit := by
  have locally : ∀ q : Orbit, ∃ C : ManifoldOrbitChart (E := E) n Q solution U, q ∈ C.chart.source := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      exact (products x).exists_manifold_orbit_chart x.property (sectionHol x) (labelHol x)
        groupChart one_mem chart_one identity compatible (free x)
  choose charts cover using locally
  exact ⟨charts,cover,manifoldOrbit_isManifold act acts hol charts cover⟩

end OfSolutionProduct

section AmbientChart

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [IsManifold 𝓘(ℂ,E) n M]
  {x : M} {coordinateSolution : E → Prop} {coordinateAction : G × E → E}
  {ambientAction : G × M → M} {tangent : U →L[ℂ] E}

/-- Transport a solution product from a configuration chart to the
manifold. The solution predicate and action only have to agree as germs
in the chosen chart. -/
theorem SolutionProduct.exists_manifold_product_germ_of_chart
    (e : OpenPartialHomeomorph M E) (e_mem : e ∈ IsManifold.maximalAtlas 𝓘(ℂ,E) n M)
    (hx : x ∈ e.source)
    (P : SolutionProduct n coordinateAction coordinateSolution (e x) tangent)
    (hn : n ≠ ∞)
    (solution_chart : ∀ᶠ z in 𝓝 (e x), coordinateSolution z ↔ solution (e.symm z))
    (action_chart : ∀ᶠ p in 𝓝 ((0 : G), e x),
      e.symm (coordinateAction p) = ambientAction (p.1, e.symm p.2))
    (action_continuous : ContinuousAt coordinateAction ((0 : G), e x))
    (action_zero : coordinateAction (0, e x) = e x) :
    ∃ R : SolutionProductGerm (U := U) ambientAction solution x,
      (∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n R.sectionMap u) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => (R.coordinates z).2) z := by
  have hy : e x ∈ e.target := e.map_source hx
  have toNear : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt hx
  have coordNear : Tendsto (P.coordinates ∘ e) (𝓝 x) (𝓝 ((0,0) : G × U)) := by
    have h := P.coordinates_smooth.continuousAt.tendsto.comp toNear
    simpa only [P.coordinates_at] using! h
  have sectionNear : Tendsto P.sectionMap (𝓝 (0 : U)) (𝓝 (e x)) := by
    simpa only [P.section_at] using P.section_smooth.continuousAt.tendsto
  have paramNear : Tendsto (fun q : G × U => (q.1,P.sectionMap q.2))
      (𝓝 ((0,0) : G × U)) (𝓝 ((0 : G),e x)) :=
    continuousAt_fst.tendsto.prodMk_nhds (sectionNear.comp continuousAt_snd.tendsto)
  have actionNear : Tendsto (fun q : G × U => coordinateAction (q.1,P.sectionMap q.2))
      (𝓝 ((0,0) : G × U)) (𝓝 (e x)) := by
    simpa only [action_zero, Function.comp_def] using action_continuous.tendsto.comp paramNear
  have sectionHol : ∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (e.symm ∘ P.sectionMap) u := by
    filter_upwards [P.section_smooth.eventually hn, sectionNear.eventually (e.open_target.mem_nhds hy)]
      with u hu ht
    exact (contMDiffAt_symm_of_mem_maximalAtlas e_mem ht).comp u hu.contMDiffAt
  have coordHol : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G × U) n (P.coordinates ∘ e) z := by
    filter_upwards [toNear.eventually (P.coordinates_smooth.eventually hn),e.open_source.mem_nhds hx]
      with z hz hs
    exact hz.contMDiffAt.comp z
      (contMDiffAt_of_mem_maximalAtlas e_mem hs)
  let R : SolutionProductGerm (U := U) ambientAction solution x := {
    coordinates := P.coordinates ∘ e
    sectionMap := e.symm ∘ P.sectionMap
    coordinates_at := P.coordinates_at
    section_at := by rw [Function.comp_apply,P.section_at,e.left_inv hx]
    coordinates_continuous := coordHol.mono fun _ hz => hz.continuousAt
    section_continuous := sectionHol.mono fun _ hu => hu.continuousAt
    covers := by
      filter_upwards [e.open_source.mem_nhds hx, toNear.eventually solution_chart,
        toNear.eventually P.covers, (paramNear.comp coordNear).eventually action_chart]
        with z hs hsol hcover hact hz
      have hcoord : coordinateSolution (e z) := hsol.mpr ((e.left_inv hs).symm ▸ hz)
      change e.symm (coordinateAction ((P.coordinates (e z)).1,P.sectionMap (P.coordinates (e z)).2)) =
        ambientAction ((P.coordinates (e z)).1,e.symm (P.sectionMap (P.coordinates (e z)).2)) at hact
      change ambientAction ((P.coordinates (e z)).1,e.symm (P.sectionMap (P.coordinates (e z)).2)) = z
      rw [← hact,hcover hcoord,e.left_inv hs]
    parametrizes := by
      filter_upwards [paramNear.eventually action_chart, P.parametrizes,
        actionNear.eventually solution_chart, actionNear.eventually (e.open_target.mem_nhds hy)]
        with q hact hparam hsol htarget
      change solution (ambientAction (q.1,e.symm (P.sectionMap q.2))) ∧
        P.coordinates (e (ambientAction (q.1,e.symm (P.sectionMap q.2)))) = q
      rw [← hact,e.right_inv htarget]
      exact ⟨hsol.mp hparam.1,hparam.2⟩ }
  have sndHol : ContMDiff 𝓘(ℂ,G × U) 𝓘(ℂ,U) n (Prod.snd : G × U → U) :=
    (contDiff_snd : ContDiff ℂ n (Prod.snd : G × U → U)).contMDiff
  exact ⟨R,sectionHol,coordHol.mono fun z hz => sndHol.contMDiffAt.comp z hz⟩

/-- The solution product in the chart selected by the manifold atlas. -/
theorem SolutionProduct.exists_manifold_product_germ
    (P : SolutionProduct n coordinateAction coordinateSolution (chartAt E x x) tangent)
    (hn : n ≠ ∞)
    (solution_chart : ∀ᶠ z in 𝓝 (chartAt E x x),
      coordinateSolution z ↔ solution ((chartAt E x).symm z))
    (action_chart : ∀ᶠ p in 𝓝 ((0 : G),chartAt E x x),
      (chartAt E x).symm (coordinateAction p) =
        ambientAction (p.1,(chartAt E x).symm p.2))
    (action_continuous : ContinuousAt coordinateAction ((0 : G),chartAt E x x))
    (action_zero : coordinateAction (0,chartAt E x x) = chartAt E x x) :
    ∃ R : SolutionProductGerm (U := U) ambientAction solution x,
      (∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n R.sectionMap u) ∧
      ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => (R.coordinates z).2) z :=
  P.exists_manifold_product_germ_of_chart (chartAt E x)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ,E)) (n := n) x) (mem_chart_source E x)
    hn solution_chart action_chart action_continuous action_zero

variable [TopologicalSpace Q] [ProperSMul Q (Subtype solution)]

include acts hol in
/-- The regular quotient inherits a complex atlas from solution products
computed separately in configuration charts. In each chart the action
and the solution predicate are the actual ones in those coordinates. -/
theorem exists_manifoldOrbit_isManifold_of_coordinate_products
    (act₀ : G × M → M) (tangents : Subtype solution → U →L[ℂ] E)
    (products : ∀ z : Subtype solution, let e := chartAt E z.val
      SolutionProduct n (fun p : G × E => e (act₀ (p.1,e.symm p.2)))
        (fun w => solution (e.symm w)) (e z.val) (tangents z))
    (hn : n ≠ ∞)
    (action_continuous : ∀ z : Subtype solution, ContinuousAt act₀ ((0 : G),z.val))
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : M)))
    (free : ∀ (z : Subtype solution) (g : Q), g • z = z → g = 1) :
    ∃ charts : Orbit → ManifoldOrbitChart (E := E) n Q solution U,
      ∃ cover : ∀ q, q ∈ (charts q).chart.source,
        letI := manifoldOrbitChartedSpace charts cover
        IsManifold 𝓘(ℂ,U) n Orbit := by
  have near : ∀ z : Subtype solution,
      ∃ R : SolutionProductGerm (U := U) act₀ solution z.val,
        (∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n R.sectionMap u) ∧
        ∀ᶠ w in 𝓝 z.val, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun w => (R.coordinates w).2) w := by
    intro z
    let e := chartAt E z.val
    have hx : z.val ∈ e.source := mem_chart_source E z.val
    have hy : e z.val ∈ e.target := e.map_source hx
    let arg : G × E → G × M := fun p => (p.1,e.symm p.2)
    have arg_cont : Tendsto arg (𝓝 ((0 : G),e z.val)) (𝓝 ((0 : G),z.val)) := by
      have h : ContinuousAt arg ((0 : G),e z.val) := continuousAt_fst.prodMk
        ((e.continuousAt_symm hy).comp (f := Prod.snd) continuousAt_snd)
      simpa only [ContinuousAt,arg,e.left_inv hx] using h
    have nearAct : Tendsto (act₀ ∘ arg) (𝓝 ((0 : G),e z.val)) (𝓝 z.val) := by
      simpa only [identity] using (action_continuous z).tendsto.comp arg_cont
    apply (products z).exists_manifold_product_germ (ambientAction := act₀) hn
    · exact Filter.Eventually.of_forall fun _ => Iff.rfl
    · filter_upwards [nearAct.eventually (e.open_source.mem_nhds hx)] with p hp
      exact e.left_inv hp
    · change Tendsto (e ∘ act₀ ∘ arg) (𝓝 ((0 : G),e z.val))
        (𝓝 (e (act₀ (0,e.symm (e z.val)))))
      rw [e.left_inv hx,identity]
      exact (e.continuousAt hx).tendsto.comp nearAct
    · change e (act₀ (0,e.symm (e z.val))) = e z.val
      rw [e.left_inv hx,identity]
  choose germs sectionHol labelHol using near
  exact exists_manifoldOrbit_isManifold act acts hol act₀ germs sectionHol labelHol
    groupChart one_mem chart_one identity compatible free

end AmbientChart

end NonlinearHodge.PaperGeometry.HitchinSlice
