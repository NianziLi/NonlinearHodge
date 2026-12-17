import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbifoldAtlas
import ComplexFiberBundle.Geometry.Hitchin.Variation.HitchinMetricLinearization
import Mathlib.Geometry.Manifold.Diffeomorph

/-! # Reflection of the Higgs component on the gauge orbit quotient -/

noncomputable section

open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section TopologicalDescent

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

local notation "Orbit" => MulAction.orbitRel.Quotient G X

/-- An involution which intertwines gauge transformations with a gauge
group automorphism induces an involution of the actual orbit quotient. -/
def orbitInvolution (r : X → X) (σ : G ≃* G) (self : Function.Involutive r)
    (equivariance : ∀ g x, r (g • x) = σ g • r x) (continuousR : Continuous r) :
    Orbit ≃ₜ Orbit := by
  let f : Orbit → Orbit := Quotient.lift (orbitMk (G := G) ∘ r) (fun a b h => by
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact orbitMk_eq_of_smul (g := σ g) ((equivariance g b).symm.trans (congrArg r hg)))
  have hf : Continuous f := isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_orbitMk.comp continuousR)
  have square : Function.Involutive f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact congrArg (orbitMk (G := G)) (self x)
  exact ⟨⟨f,f,square,square⟩,hf,hf⟩

@[simp] theorem orbitInvolution_apply_mk (r : X → X) (σ : G ≃* G) (self : Function.Involutive r)
    (equivariance : ∀ g x, r (g • x) = σ g • r x) (continuousR : Continuous r) (x : X) :
    orbitInvolution r σ self equivariance continuousR (orbitMk (G := G) x) = orbitMk (G := G) (r x) := rfl

theorem orbitInvolution_involutive (r : X → X) (σ : G ≃* G) (self : Function.Involutive r)
    (equivariance : ∀ g x, r (g • x) = σ g • r x) (continuousR : Continuous r) :
    Function.Involutive (orbitInvolution r σ self equivariance continuousR) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact congrArg (orbitMk (G := G)) (self x)

end TopologicalDescent

section Ambient

variable {G M E : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  {solution : M → Prop} [MulAction G (Subtype solution)]

/-- A holomorphic involution on configurations which preserves the
equations and intertwines the gauge action. -/
structure SolutionInvolution (n : WithTop ℕ∞) (solution : M → Prop) [MulAction G (Subtype solution)]
    (σ : G ≃* G) where
  reflect : M → M
  involutive : Function.Involutive reflect
  preserves : ∀ x, solution x → solution (reflect x)
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) n reflect
  gauge : ∀ g (x : Subtype solution),
    reflect (g • x).val = (σ g • (⟨reflect x.val,preserves x.val x.property⟩ : Subtype solution)).val

namespace SolutionInvolution

variable {n : WithTop ℕ∞} {σ : G ≃* G}
  (R : SolutionInvolution (E := E) n solution σ)

/-- Restrict the ambient reflection to the solution locus. -/
def onSolution (x : Subtype solution) : Subtype solution :=
  ⟨R.reflect x.val,R.preserves _ x.property⟩

theorem onSolution_involutive : Function.Involutive R.onSolution :=
  fun x => Subtype.ext (R.involutive x.val)

theorem onSolution_smul (g : G) (x : Subtype solution) : R.onSolution (g • x) = σ g • R.onSolution x :=
  Subtype.ext (R.gauge g x)

theorem continuous_onSolution : Continuous R.onSolution :=
  (R.holomorphic.continuous.comp continuous_subtype_val).subtype_mk _

/-- The reflection on the solution orbit quotient. -/
def onOrbit : MulAction.orbitRel.Quotient G (Subtype solution) ≃ₜ
    MulAction.orbitRel.Quotient G (Subtype solution) :=
  orbitInvolution R.onSolution σ R.onSolution_involutive R.onSolution_smul R.continuous_onSolution

@[simp] theorem onOrbit_mk (x : Subtype solution) :
    R.onOrbit (orbitMk (G := G) x) = orbitMk (G := G) (R.onSolution x) := rfl

theorem onOrbit_involutive : Function.Involutive R.onOrbit :=
  orbitInvolution_involutive R.onSolution σ R.onSolution_involutive R.onSolution_smul R.continuous_onSolution

/-- A base projection invariant under the configuration reflection remains
invariant after passing to the solution orbit quotient. -/
theorem onOrbit_over {S : Type*} (base : MulAction.orbitRel.Quotient G (Subtype solution) → S)
    (p : M → S) (base_mk : ∀ x, base (orbitMk (G := G) x) = p x.val)
    (preservesBase : ∀ x, p (R.reflect x) = p x) :
    ∀ q, base (R.onOrbit q) = base q := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    change base (R.onOrbit (orbitMk (G := G) x)) = base (orbitMk (G := G) x)
    rw [R.onOrbit_mk,base_mk,base_mk]
    exact preservesBase x.val

end SolutionInvolution

end Ambient

section HiggsPairs

variable {G P B U F : Type*} [Group G]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [TopologicalSpace P] [ChartedSpace B P]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]

/-- The local solution locus in configuration coordinates. -/
def HiggsPairSolution (dbar : P → U →L[ℂ] F)
    (L : P → HitchinMetric.Linearization B U F) (curvature : P → F)
    (connection : P → U) (cartan : P → U →L[ℝ] U)
    (stable : P → U → Prop) (z : P × U) : Prop :=
  dbar z.1 z.2 = 0 ∧ (L z.1).residual (curvature z.1) (connection z.1) z.2 (cartan z.1) = 0 ∧
    stable z.1 z.2

local instance instChartedSpaceProd_paperGeometry : ChartedSpace (B × U) (P × U) := prodChartedSpace B P U U

/-- Negating the Higgs component preserves both equations and commutes
with gauge actions that are linear on the Higgs component. -/
def SolutionInvolution.ofHiggsPairs (n : WithTop ℕ∞) (dbar : P → U →L[ℂ] F)
    (L : P → HitchinMetric.Linearization B U F) (curvature : P → F)
    (connection : P → U) (cartan : P → U →L[ℝ] U)
    (stable : P → U → Prop) (stable_neg : ∀ p φ, stable p (-φ) ↔ stable p φ)
    [MulAction G (Subtype (HiggsPairSolution dbar L curvature connection cartan stable))]
    (baseGauge : G → P → P) (fiberGauge : G → P → U →ₗ[ℂ] U)
    (gauge : ∀ (g : G) (z : Subtype (HiggsPairSolution dbar L curvature connection cartan stable)),
      (g • z).val = (baseGauge g z.val.1,fiberGauge g z.val.1 z.val.2)) :
    SolutionInvolution (E := B × U) n
      (HiggsPairSolution dbar L curvature connection cartan stable) (MulEquiv.refl G) := by
  let R : P × U → P × U := fun z => (z.1,-z.2)
  refine ⟨R,fun z => Prod.ext rfl (neg_neg _),?_,?_,?_⟩
  · rintro ⟨p,φ⟩ ⟨h₁,h₂,h₃⟩
    exact ⟨by simp only [R,map_neg,h₁,neg_zero],by simpa only [R,HitchinMetric.Linearization.residual_neg_higgs] using h₂,
      (stable_neg p φ).2 h₃⟩
  · have hneg : ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,U) n (fun u : U => -u) :=
      contDiff_neg.contMDiff
    have h : ContMDiff ((𝓘(ℂ,B)).prod 𝓘(ℂ,U)) ((𝓘(ℂ,B)).prod 𝓘(ℂ,U)) n R :=
      contMDiff_fst.prodMk (hneg.comp contMDiff_snd)
    simpa only [← modelWithCornersSelf_prod] using h
  · intro g z
    rw [gauge,show MulEquiv.refl G g = g from rfl,gauge]
    refine Prod.ext rfl ?_
    change -(fiberGauge g z.val.1 z.val.2) = fiberGauge g z.val.1 (-z.val.2)
    rw [map_neg]

end HiggsPairs

section RegularCharts

variable {Q M E U V : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : M → Prop} [MulAction Q (Subtype solution)]
  {n : WithTop ℕ∞} {σ : Q ≃* Q}
  (R : SolutionInvolution (E := E) n solution σ)
  (C : ManifoldOrbitChart (E := E) n Q solution U)
  (D : ManifoldOrbitChart (E := E) n Q solution V)
  (act : Q → M → M)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) x)

local notation "Orbit" => MulAction.orbitRel.Quotient Q (Subtype solution)

include acts hol in
/-- The local expression of the descended involution is obtained from
one fixed transporter and the target label. -/
theorem ManifoldOrbitChart.involution_transition_contDiffAt
    {u : U} (hu : u ∈ C.chart.target) (himg : R.onOrbit (C.chart.symm u) ∈ D.chart.source) :
    ContDiffAt ℂ n (D.chart ∘ R.onOrbit ∘ C.chart.symm) u := by
  let v := D.chart (R.onOrbit (C.chart.symm u))
  have hv : v ∈ D.chart.target := D.chart.map_source himg
  let x := C.lift u
  let y := D.lift v
  have pair : orbitMk (G := Q) y = orbitMk (G := Q) (R.onSolution x) := by
    rw [← R.onOrbit_mk x,C.represents u hu]
    exact (D.represents v hv).trans (D.chart.left_inv himg)
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' pair))
  change g • R.onSolution x = y at hg
  have moved : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n
      (fun w => (g • R.onSolution (C.lift w) : Subtype solution).val) u := by
    have reflection : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n
        (R.reflect ∘ Subtype.val ∘ C.lift) u :=
      ContMDiffAt.comp (f := Subtype.val ∘ C.lift) (g := R.reflect) u
        (R.holomorphic x.val) (C.lift_smooth u hu)
    simp only [acts]
    exact (hol g (R.reflect x.val)).comp u reflection
  have smooth : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,V) n
      (fun w => D.label (g • R.onSolution (C.lift w) : Subtype solution).val) u :=
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V) n D.label (g • R.onSolution x : Subtype solution).val from
      hg.symm ▸ D.label_smooth v hv).comp u moved
  have near : Tendsto (fun w => g • R.onSolution (C.lift w)) (𝓝 u) (𝓝 y) := by
    rw [← hg]
    exact tendsto_subtype_rng.2 moved.continuousAt
  apply smooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds hu,near.eventually (D.label_germ v hv)]
    with w hw hlabel
  change D.chart (R.onOrbit (C.chart.symm w)) = D.label (g • R.onSolution (C.lift w) : Subtype solution).val
  rw [← C.represents w hw,R.onOrbit_mk,← orbitMk_eq_of_smul (rfl : g • R.onSolution (C.lift w) = _)]
  exact hlabel

/-- For the regular-slice atlas on the orbit quotient, the descended
reflection is a holomorphic diffeomorphism. -/
def SolutionInvolution.onRegularOrbit
    (charts : Orbit → ManifoldOrbitChart (E := E) n Q solution U)
    (cover : ∀ q, q ∈ (charts q).chart.source) :
    letI := manifoldOrbitChartedSpace charts cover
    Diffeomorph 𝓘(ℂ,U) 𝓘(ℂ,U) Orbit Orbit n := by
  letI := manifoldOrbitChartedSpace charts cover
  have smooth : ContMDiff 𝓘(ℂ,U) 𝓘(ℂ,U) n R.onOrbit := by
    intro q
    let C₀ := charts q
    let D₀ := charts (R.onOrbit q)
    have qC : q ∈ C₀.chart.source := cover q
    have qD : R.onOrbit q ∈ D₀.chart.source := cover (R.onOrbit q)
    have hu : C₀.chart q ∈ C₀.chart.target := C₀.chart.map_source qC
    have hi : R.onOrbit (C₀.chart.symm (C₀.chart q)) ∈ D₀.chart.source := by
      rwa [C₀.chart.left_inv qC]
    have hlocal := ManifoldOrbitChart.involution_transition_contDiffAt R C₀ D₀ act acts hol hu hi
    refine contMDiffAt_iff.mpr ⟨R.onOrbit.continuous.continuousAt,?_⟩
    simpa [C₀,D₀,manifoldOrbitChartedSpace,writtenInExtChartAt,mfld_simps] using!
      hlocal.contDiffWithinAt (s := range 𝓘(ℂ,U))
  exact ⟨R.onOrbit.toEquiv,smooth,smooth⟩

end RegularCharts

section ReflectedSlices

variable {Q M E U : Type*} [Group Q] [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  {solution : M → Prop} [MulAction Q (Subtype solution)]
  {n : WithTop ℕ∞} {σ : Q ≃* Q}
  (R : SolutionInvolution (E := E) n solution σ)

namespace SolutionInvolution

/-- The induced identification of stabilizers is the restriction of
the gauge group automorphism. -/
def stabilizerEquiv (x : Subtype solution) :
    MulAction.stabilizer Q x ≃* MulAction.stabilizer Q (R.onSolution x) := by
  have stab : (MulAction.stabilizer Q x).map σ.toMonoidHom =
      MulAction.stabilizer Q (R.onSolution x) := by
    apply Subgroup.ext
    intro g
    rw [Subgroup.mem_map,MulAction.mem_stabilizer_iff]
    constructor
    · rintro ⟨h,hh,rfl⟩
      change σ h • R.onSolution x = R.onSolution x
      rw [← R.onSolution_smul h x,MulAction.mem_stabilizer_iff.mp hh]
    · intro hg
      obtain ⟨h,rfl⟩ := σ.surjective g
      refine ⟨h,MulAction.mem_stabilizer_iff.mpr (R.onSolution_involutive.injective ?_),rfl⟩
      rw [R.onSolution_smul,hg]
  exact ((MulAction.stabilizer Q x).equivMapOfInjective σ.toMonoidHom σ.injective).trans
    (MulEquiv.subgroupCongr stab)

omit [TopologicalSpace Q] in
@[simp] theorem stabilizerEquiv_val (x : Subtype solution) (h : MulAction.stabilizer Q x) :
    (R.stabilizerEquiv x h).val = σ h.val := rfl

end SolutionInvolution

/-- Transport the holomorphic slice germ along the ambient involution.
Only the gauge coordinate is transformed by the gauge automorphism. -/
def HolomorphicSliceAt.reflect {u : U} (P : HolomorphicSliceAt (E := E) n Q solution u)
    (continuousσ : Continuous σ) (involutiveσ : Function.Involutive σ) :
    HolomorphicSliceAt (E := E) n Q solution u := by
  let lift := R.onSolution ∘ P.slice
  let move : Q × U → Q × U := Prod.map σ id
  have continuousMove : Continuous move := continuousσ.prodMap continuous_id
  have near : Tendsto R.onSolution (𝓝 (lift u)) (𝓝 (P.slice u)) := by
    have h := R.continuous_onSolution.continuousAt (x := R.onSolution (P.slice u)).tendsto
    rw [R.onSolution_involutive (P.slice u)] at h
    exact h
  refine {
    slice := lift
    coordinates := move ∘ P.coordinates ∘ R.onSolution
    label := P.label ∘ R.reflect
    slice_holomorphic := ?_
    label_holomorphic := ?_
    label_eq := near.eventually P.label_eq
    continuous_coordinates := ?_
    left := ?_
    right := ?_ }
  · change ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (R.reflect ∘ Subtype.val ∘ P.slice) u
    exact ContMDiffAt.comp (f := Subtype.val ∘ P.slice) (g := R.reflect) u
      (R.holomorphic (P.slice u).val) P.slice_holomorphic
  · change ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (P.label ∘ R.reflect) (R.reflect (P.slice u).val)
    have h : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n P.label (R.reflect (R.reflect (P.slice u).val)) := by
      rw [R.involutive]
      exact P.label_holomorphic
    exact h.comp _ (R.holomorphic _)
  · have h := (continuousMove.continuousAt (x := P.coordinates (P.slice u))).tendsto.comp
        (P.continuous_coordinates.tendsto.comp near)
    change Tendsto (move ∘ P.coordinates ∘ R.onSolution) (𝓝 (lift u))
      (𝓝 (move (P.coordinates (R.onSolution (lift u)))))
    rw [show R.onSolution (lift u) = P.slice u from R.onSolution_involutive (P.slice u)]
    exact h
  · filter_upwards [near.eventually P.left] with z hz
    change σ (P.coordinates (R.onSolution z)).1 • R.onSolution (P.slice (P.coordinates (R.onSolution z)).2) = z
    rw [← R.onSolution_smul, hz,R.onSolution_involutive]
  · have center : move (1,u) = (1,u) := Prod.ext (σ.map_one) rfl
    have close : Tendsto move (𝓝 (1,u)) (𝓝 (1,u)) := by
      simpa only [center] using continuousMove.continuousAt (x := (1,u)).tendsto
    filter_upwards [close.eventually P.right] with p hp
    change move (P.coordinates (R.onSolution (p.1 • R.onSolution (P.slice p.2)))) = p
    rw [R.onSolution_smul,R.onSolution_involutive]
    change move (P.coordinates ((move p).1 • P.slice (move p).2)) = p
    rw [hp]
    exact Prod.ext (involutiveσ p.1) rfl

end ReflectedSlices

section FiniteCharts

variable {Q M E U V : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : M → Prop} [MulAction Q (Subtype solution)] [ContinuousConstSMul Q (Subtype solution)]
  {n : WithTop ℕ∞} {σ : Q ≃* Q} (R : SolutionInvolution (E := E) n solution σ)
  {x y : Subtype solution} [MulAction (MulAction.stabilizer Q x) U] [MulAction (MulAction.stabilizer Q y) V]
  (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
  (D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V)
  (act : Q → M → M)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) x)

include acts hol in
/-- On the finite quotient charts, the reflection is represented by
inverse holomorphic germs intertwining the finite point stabilizers. -/
theorem FiniteHolomorphicOrbitChart.involution_germs
    (continuousσ : Continuous σ) (involutiveσ : Function.Involutive σ)
    (u : C.source) (v : D.source) (point : R.onOrbit (C.projection u) = D.projection v) :
    ∃ τ : MulAction.stabilizer (MulAction.stabilizer Q x) (u : U) ≃*
        MulAction.stabilizer (MulAction.stabilizer Q y) (v : V),
      ∃ f : U → V, ∃ back : V → U,
      f u = (v : V) ∧ back v = (u : U) ∧
      ContDiffAt ℂ n f (u : U) ∧ ContDiffAt ℂ n back (v : V) ∧
      (back ∘ f =ᶠ[𝓝 (u : U)] id) ∧ (f ∘ back =ᶠ[𝓝 (v : V)] id) ∧
      (∀ᶠ w in 𝓝 (u : U), ∃ hw : w ∈ C.source, ∃ hz : f w ∈ D.source,
        R.onOrbit (C.projection ⟨w,hw⟩) = D.projection ⟨f w,hz⟩) ∧
      ∀ᶠ w in 𝓝 (u : U), ∀ h, f (h.val • w) = (τ h).val • f w := by
  let P := HolomorphicSliceAt.reflect R (C.germAt u u.property) continuousσ involutiveσ
  let P' := D.germAt v v.property
  have sliceP (w : U) : P.slice w = R.onSolution (C.slice w) := by
    change R.onSolution ((C.germAt u u.property).slice w) = R.onSolution (C.slice w)
    rw [C.germ_slice]
  have sliceP' (z : V) : P'.slice z = D.slice z := congrFun (D.germ_slice v v.property) z
  have same : orbitMk (G := Q) (P'.slice v) = orbitMk (G := Q) (P.slice u) := by
    rw [sliceP',sliceP,← R.onOrbit_mk,← C.projection_eq u,← D.projection_eq v]
    exact point.symm
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' same))
  have hmove : g • R.onSolution (C.slice u) = D.slice v := by
    simpa only [sliceP,sliceP'] using hg
  let τ₀ := ((C.stabilizerEquiv u).trans (R.stabilizerEquiv (C.slice u))).trans
    (transporterStabilizerEquiv g hmove)
  let τ := τ₀.trans (D.stabilizerEquiv v).symm
  obtain ⟨hf,hb,hhol,hback,left,right,project⟩ := P.biholomorphic_transition P' act acts hol g hg
  let f := P.transition P' act g
  refine ⟨τ,f,P'.transition P act g⁻¹,hf,hb,hhol,hback,left,right,?_,?_⟩
  · have nearF : Tendsto f (𝓝 (u : U)) (𝓝 (v : V)) := by
      change Tendsto (P.transition P' act g) _ _
      simpa only [hf] using hhol.continuousAt.tendsto
    filter_upwards [C.open_source.mem_nhds u.property,nearF.eventually (D.open_source.mem_nhds v.property),
      project] with w hw hz hp
    refine ⟨hw,hz,?_⟩
    rw [C.projection_eq,D.projection_eq,R.onOrbit_mk]
    simpa only [sliceP,sliceP'] using hp.symm
  · letI := C.finite_stabilizer
    letI : Finite (MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    apply Filter.eventually_all.mpr
    intro h
    let k := (τ h).val
    have kcoe : k.val = g * σ h.val.val * g⁻¹ := by
      have he := congrArg Subtype.val ((D.stabilizerEquiv v).apply_symm_apply (τ₀ h))
      simpa only [k,τ,τ₀,MulEquiv.trans_apply,FiniteHolomorphicOrbitChart.stabilizerEquiv_val,
        SolutionInvolution.stabilizerEquiv_val,transporterStabilizerEquiv_val] using he
    have comm : k.val * g = g * σ h.val.val := by rw [kcoe]; simp [mul_assoc]
    have fixU : h.val • (u : U) = u := MulAction.mem_stabilizer_iff.mp h.property
    have fixV : k • (v : V) = v := MulAction.mem_stabilizer_iff.mp (τ h).property
    have eU : ∀ᶠ w in 𝓝 (u : U), P.slice (h.val • w) = σ h.val.val • P.slice w := by
      filter_upwards [C.open_source.mem_nhds u.property] with w hw
      rw [sliceP,sliceP,C.slice_equivariant h.val w hw,R.onSolution_smul]
    have eV : ∀ᶠ w in 𝓝 (v : V), P'.slice (k • w) = k.val • P'.slice w := by
      filter_upwards [D.open_source.mem_nhds v.property] with w hw
      simpa only [sliceP'] using D.slice_equivariant k w hw
    exact P.transition_equivariant P' act acts hol g hg (σ h.val.val) k.val comm
      _ _ fixU fixV (C.action_holomorphic h.val u u.property).continuousAt
      (D.action_holomorphic k v v.property).continuousAt eU eV

end FiniteCharts

end NonlinearHodge.PaperGeometry.HitchinSlice
