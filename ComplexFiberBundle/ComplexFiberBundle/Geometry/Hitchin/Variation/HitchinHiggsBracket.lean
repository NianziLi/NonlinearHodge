import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinHiggsOrbitField

/-! # The Lie bracket of the Higgs field on the regular orbit space -/

noncomputable section

open Filter Set VectorField
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

section CurveDerivatives

variable {G E W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  {solution : E → Prop} [MulAction G (Subtype solution)]
  {x : Subtype solution} {F L : E → W}

/-- Two ambient functions agreeing only on the solution locus have
the same derivative on each represented solution velocity. -/
theorem SolutionCurveAt.fderiv_eq_of_solutionGerm
    (c : SolutionCurveAt (E := E) x)
    (hF : DifferentiableAt ℂ F x.val) (hL : DifferentiableAt ℂ L x.val)
    (eq : F ∘ Subtype.val =ᶠ[𝓝 x] L ∘ Subtype.val) :
    fderiv ℂ F x.val c.velocity = fderiv ℂ L x.val c.velocity := by
  let p : ℂ → E := Subtype.val ∘ c.curve
  have hp : DifferentiableAt ℂ p 0 := mdifferentiableAt_iff_differentiableAt.mp c.differentiable
  have h0 : p 0 = x.val := congrArg Subtype.val c.center
  have same : F ∘ p =ᶠ[𝓝 0] L ∘ p := c.tendsto_center.eventually eq
  have d := congrArg (fun A : ℂ →L[ℂ] W => A 1) same.fderiv_eq
  rw [fderiv_comp 0 (h0.symm ▸ hF) hp,fderiv_comp 0 (h0.symm ▸ hL) hp] at d
  have vel : c.velocity = fderiv ℂ p 0 1 := by
    unfold SolutionCurveAt.velocity
    rw [mfderiv_eq_fderiv]
    rfl
  simpa only [ContinuousLinearMap.comp_apply,h0,vel] using d

/-- Equality on the solution germ also determines the derivative
on the sum of a solution velocity and an infinitesimal gauge term. -/
theorem OrbitTangentRepresentative.fderiv_eq_of_solutionGerm
    {v : E} (a : OrbitTangentRepresentative (G := G) x v)
    (hF : DifferentiableAt ℂ F x.val) (hL : DifferentiableAt ℂ L x.val)
    (eq : F ∘ Subtype.val =ᶠ[𝓝 x] L ∘ Subtype.val) :
    fderiv ℂ F x.val v = fderiv ℂ L x.val v := by
  let D := fderiv ℂ F x.val
  let D' := fderiv ℂ L x.val
  calc
    D v = D (a.path.velocity + a.gauge.velocity) := congrArg D a.decomposition
    _ = D' (a.path.velocity + a.gauge.velocity) := by
      rw [map_add D,map_add D']
      exact congrArg₂ (· + ·) (a.path.fderiv_eq_of_solutionGerm hF hL eq)
        (a.gauge.fderiv_eq_of_solutionGerm hF hL eq)
    _ = D' v := congrArg D' a.decomposition.symm

end CurveDerivatives

section VaryingDirections

variable {U B : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Differentiating a family of fields in a direction which kills the
base coefficient gives the same derivative as freezing that coefficient. -/
private theorem fderiv_clm_apply_eq_const {P : U → B →L[ℂ] U} {μ : U → B} {u v : U}
    (hP : DifferentiableAt ℂ P u) (hμ : DifferentiableAt ℂ μ u)
    (stationary : fderiv ℂ μ u v = 0) :
    fderiv ℂ (fun w => P w (μ w)) u v = fderiv ℂ (fun w => P w (μ u)) u v := by
  rw [(hP.hasFDerivAt.clm_apply hμ.hasFDerivAt).fderiv,
    (hP.hasFDerivAt.clm_apply (hasFDerivAt_const (μ u) u)).fderiv]
  simp [stationary]

/-- The bracket of fields with varying coefficients equals the bracket
with those coefficients frozen if both cross derivatives vanish. -/
theorem lieBracket_apply_eq_of_stationary {P : U → B →L[ℂ] U} {μ ν : U → B} {u : U}
    (hP : DifferentiableAt ℂ P u) (hμ : DifferentiableAt ℂ μ u) (hν : DifferentiableAt ℂ ν u)
    (hμν : fderiv ℂ μ u (P u (ν u)) = 0) (hνμ : fderiv ℂ ν u (P u (μ u)) = 0) :
    lieBracket ℂ (fun w => P w (μ w)) (fun w => P w (ν w)) u =
      lieBracket ℂ (fun w => P w (μ u)) (fun w => P w (ν u)) u := by
  simp only [lieBracket_eq]
  rw [fderiv_clm_apply_eq_const hP hμ hμν,fderiv_clm_apply_eq_const hP hν hνμ]

end VaryingDirections

section Brackets

open SemisimpleEnergy

variable {G H K U B : Type*} [Group G]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup B] [NormedSpace ℂ B]
  {solution : H × K → Prop} [MulAction G (Subtype solution)] {n : WithTop ℕ∞}

local notation "Orbit" => MulAction.orbitRel.Quotient G (Subtype solution)
local notation "π" => orbitMk (G := G) (X := Subtype solution)
local notation "IQ" => 𝓘(ℂ,U)

variable (charts : MulAction.orbitRel.Quotient G (Subtype solution) →
    ManifoldOrbitChart (E := H × K) n G solution U)
  (cover : ∀ q, q ∈ (charts q).chart.source)
  (act : G → (H × K) → H × K)
  (acts : ∀ g (x : Subtype solution), (g • x).val = act g x)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) n (act g) x)
  (hn : 1 ≤ n) (h₂ : 2 ≤ n)
  (κ : B →L[ℂ] (K →L[ℂ] H))
  (θ : MulAction.orbitRel.Quotient G (Subtype solution) → B →L[ℂ] U)
  (represented : ∀ (x : Subtype solution) (b : B),
    Nonempty (OrbitTangentRepresentative (G := G) x (configurationHiggsLinear κ x.val b)))
  (descends : ∀ (x : Subtype solution) (b : B),
    orbitDifferentialAt charts cover act acts hol hn x (configurationHiggsLinear κ x.val b) =
      θ (orbitMk (G := G) x) b)

/-- The coefficients of the descended field in a regular orbit chart. -/
def chartHiggs [ChartedSpace U Orbit] (C : ManifoldOrbitChart (E := H × K) n G solution U)
    (u : U) : B →L[ℂ] U :=
  (show U →L[ℂ] U from mfderiv IQ IQ C.chart (C.chart.symm u)).comp (θ (C.chart.symm u))

private theorem label_lift_eq (C : ManifoldOrbitChart (E := H × K) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) : C.label (C.lift u).val = u := by
  have h := (C.label_germ u hu).self_of_nhds
  exact h.symm.trans (by rw [C.represents u hu,C.chart.right_inv hu])

include acts hol h₂ represented descends in
/-- The chart field and the ambient configuration field are related
on a solution germ. This uses a fixed label even at nearby points
which are not themselves the chosen slice lift. -/
theorem configurationHiggs_chartRelation
    (C : ManifoldOrbitChart (E := H × K) n G solution U) (hC : ∃ q, C = charts q)
    {u : U} (hu : u ∈ C.chart.target) (b : B) :
    letI := manifoldOrbitChartedSpace charts cover
    (fun z : Subtype solution => fderiv ℂ C.label z.val (configurationHiggsLinear κ z.val b)) =ᶠ[
      𝓝 (C.lift u)] fun z => chartHiggs θ C (C.label z.val) b := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  have Cmem : C.chart ∈ atlas U Orbit := by
    obtain ⟨q,rfl⟩ := hC
    exact mem_range_self q
  have source : π (C.lift u) ∈ C.chart.source := by
    rw [C.represents u hu]
    exact C.chart.map_target hu
  have hlabel : ContDiffAt ℂ 2 C.label (C.lift u).val :=
    ((C.label_smooth u hu).contDiffAt).of_le h₂
  have smooth : ∀ᶠ z : Subtype solution in 𝓝 (C.lift u), ContDiffAt ℂ 2 C.label z.val :=
    continuous_subtype_val.continuousAt.eventually (hlabel.eventually (by norm_num))
  have image : ∀ᶠ z in 𝓝 (C.lift u), π z ∈ C.chart.source :=
    continuous_orbitMk.continuousAt (C.chart.open_source.mem_nhds source)
  filter_upwards [smooth,image,eventually_eventually_nhds.mpr (C.label_germ u hu)] with z hz hsource germ
  obtain ⟨a⟩ := represented z b
  have eq := a.projected_chain_rule charts cover act acts hol hn
    (mdifferentiableAt_iff_differentiableAt.mpr (hz.differentiableAt (by norm_num)))
    (mdifferentiableAt_atlas Cmem hsource) germ
  rw [mfderiv_eq_fderiv,descends] at eq
  have inverse : C.chart.symm (C.label z.val) = π z := by
    rw [← germ.self_of_nhds,C.chart.left_inv hsource]
  change _ = mfderiv IQ IQ C.chart (C.chart.symm (C.label z.val))
    (θ (C.chart.symm (C.label z.val)) b)
  rw [inverse]
  exact eq.symm

include acts hol h₂ represented descends in
/-- The bracket in quotient coordinates vanishes for the fields of
two fixed base directions, using the actual solution and gauge
curves representing them. -/
theorem configurationHiggs_lieBracket_in_chart
    (C : ManifoldOrbitChart (E := H × K) n G solution U) (hC : ∃ q, C = charts q)
    {u : U} (hu : u ∈ C.chart.target) (b c : B) :
    letI := manifoldOrbitChartedSpace charts cover
    lieBracket ℂ (fun w => chartHiggs θ C w b) (fun w => chartHiggs θ C w c) u = 0 := by
  letI := manifoldOrbitChartedSpace charts cover
  let x := C.lift u
  let a := configurationField (κ b)
  let d := configurationField (κ c)
  let A := fun w => chartHiggs θ C w b
  let D := fun w => chartHiggs θ C w c
  have hu' : C.label x.val = u := label_lift_eq C hu
  have hL : ContDiffAt ℂ 2 C.label x.val := ((C.label_smooth u hu).contDiffAt).of_le h₂
  have hL₁ := hL.differentiableAt (by norm_num)
  have hL₂ := (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : DifferentiableAt ℂ A (C.label x.val) := by
    rw [hu']
    exact configurationHiggs_holomorphic_in_chart charts cover act acts hol hn h₂ κ θ
      represented descends C hC hu (fun _ => b) (differentiableAt_const b)
  have hD : DifferentiableAt ℂ D (C.label x.val) := by
    rw [hu']
    exact configurationHiggs_holomorphic_in_chart charts cover act acts hol hn h₂ κ θ
      represented descends C hC hu (fun _ => c) (differentiableAt_const c)
  have relA : (fun y => fderiv ℂ C.label y (a y)) ∘ Subtype.val =ᶠ[𝓝 x] (A ∘ C.label) ∘ Subtype.val :=
    configurationHiggs_chartRelation charts cover act acts hol hn h₂ κ θ represented descends C hC hu b
  have relD : (fun y => fderiv ℂ C.label y (d y)) ∘ Subtype.val =ᶠ[𝓝 x] (D ∘ C.label) ∘ Subtype.val :=
    configurationHiggs_chartRelation charts cover act acts hol hn h₂ κ θ represented descends C hC hu c
  obtain ⟨ca⟩ := represented x b
  obtain ⟨cd⟩ := represented x c
  have da := cd.fderiv_eq_of_solutionGerm (hL₂.clm_apply a.differentiableAt)
    (hA.comp x.val hL₁) relA
  have dd := ca.fderiv_eq_of_solutionGerm (hL₂.clm_apply d.differentiableAt)
    (hD.comp x.val hL₁) relD
  have eq := lieBracket_related_of_directions x.val hL a.differentiableAt d.differentiableAt hA hD
    relA.self_of_nhds relD.self_of_nhds da dd
  rw [show lieBracket ℂ a d x.val = 0 from configurationField_lieBracket _ _ _,map_zero,hu'] at eq
  exact eq.symm

include acts hol h₂ represented descends in
/-- The coordinate map, viewed as a family of continuous linear
maps on the base tangent, is holomorphic. -/
theorem chartHiggs_differentiableAt
    (C : ManifoldOrbitChart (E := H × K) n G solution U) (hC : ∃ q, C = charts q)
    {u : U} (hu : u ∈ C.chart.target) :
    letI := manifoldOrbitChartedSpace charts cover
    DifferentiableAt ℂ (chartHiggs θ C) u := by
  letI := manifoldOrbitChartedSpace charts cover
  let z : U → H × K := Subtype.val ∘ C.lift
  have hz : DifferentiableAt ℂ z u := (C.lift_smooth u hu).contDiffAt.differentiableAt (ne_of_gt (lt_of_lt_of_le (by norm_num) hn))
  have hD : DifferentiableAt ℂ (fderiv ℂ C.label) (z u) :=
    ((C.label_smooth u hu).contDiffAt.fderiv_right (m := 1) (by simpa using! h₂)).differentiableAt (by norm_num)
  have hp := (hD.comp u hz).clm_comp ((configurationHiggsLinear κ).differentiableAt.comp u hz)
  apply hp.congr_of_eventuallyEq
  filter_upwards [C.chart.open_target.mem_nhds hu] with w hw
  apply ContinuousLinearMap.ext
  intro b
  obtain ⟨a⟩ := represented (C.lift w) b
  have eq := a.chart_projection charts cover act acts hol hn C hw hC
  rw [descends,C.represents w hw,mfderiv_eq_fderiv] at eq
  exact eq

/-- The forward and inverse chart differentials identify the
coordinate coefficient with the manifold tangent. -/
private theorem chartHiggs_inverse_transport [ChartedSpace U Orbit]
    (C : ManifoldOrbitChart (E := H × K) n G solution U)
    (he : C.chart.MDifferentiable IQ IQ) {w : U} (hw : w ∈ C.chart.target) (b : B) :
    mfderiv IQ IQ C.chart.symm w (chartHiggs θ C w b) = θ (C.chart.symm w) b := by
  have h := he.symm_comp_deriv (C.chart.map_target hw)
  rw [C.chart.right_inv hw] at h
  exact DFunLike.congr_fun h (θ (C.chart.symm w) b)

include acts hol h₂ represented descends in
/-- The nonabelian Kodaira–Spencer field satisfies the manifold
Higgs bracket condition on holomorphic base directions. The
configuration comparison is used only on the solution germ. -/
theorem configurationHiggs_mlieBracket_eq_zero [CompleteSpace U]
    {S A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace S] [ChartedSpace A S]
    (base : Orbit → S) (μ ν : S → B) (q : Orbit)
    (hμ : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) μ (base q))
    (hν : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ν (base q)) :
    letI := manifoldOrbitChartedSpace charts cover
    letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
    letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
    MDifferentiableAt IQ 𝓘(ℂ,A) base q →
    (∀ b, mfderiv IQ 𝓘(ℂ,A) base q (θ q b) = (0 : A)) →
    mlieBracket IQ (fun y => θ y (μ (base y))) (fun y => θ y (ν (base y))) q = 0 := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  intro hbase vertical
  let C := charts q
  let u := C.chart q
  have hs : q ∈ C.chart.source := cover q
  have hu : u ∈ C.chart.target := C.chart.map_source hs
  have hq : C.chart.symm u = q := C.chart.left_inv hs
  have hm : C.chart ∈ atlas U Orbit := mem_range_self q
  have he : C.chart.MDifferentiable IQ IQ := ⟨mdifferentiableOn_atlas hm,mdifferentiableOn_atlas_symm hm⟩
  have hC : ∃ y, C = charts y := ⟨q,rfl⟩
  let P := chartHiggs θ C
  have hP := chartHiggs_differentiableAt charts cover act acts hol hn h₂ κ θ represented descends C hC hu
  let μC : U → B := μ ∘ base ∘ C.chart.symm
  let νC : U → B := ν ∘ base ∘ C.chart.symm
  have hbase' : MDifferentiableAt IQ 𝓘(ℂ,A) base (C.chart.symm u) := by
    rwa [hq]
  have hβ : MDifferentiableAt IQ 𝓘(ℂ,A) (base ∘ C.chart.symm) u :=
    hbase'.comp u (he.mdifferentiableAt_symm hu)
  have diff (ρ : S → B) (hρ : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base q)) :
      DifferentiableAt ℂ (ρ ∘ base ∘ C.chart.symm) u := by
    have hr : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ ((base ∘ C.chart.symm) u) := by
      change MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base (C.chart.symm u))
      rwa [hq]
    exact mdifferentiableAt_iff_differentiableAt.mp (hr.comp u hβ)
  have stationary (ρ : S → B) (hρ : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base q)) (b : B) :
      fderiv ℂ (ρ ∘ base ∘ C.chart.symm) u (P u b) = 0 := by
    have hr : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ ((base ∘ C.chart.symm) u) := by
      change MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base (C.chart.symm u))
      rwa [hq]
    have cast : fderiv ℂ (ρ ∘ base ∘ C.chart.symm) u (P u b) =
        mfderiv IQ 𝓘(ℂ,B) (ρ ∘ base ∘ C.chart.symm) u (P u b) := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [cast,mfderiv_comp u hr hβ,
      mfderiv_comp u hbase' (he.mdifferentiableAt_symm hu)]
    change mfderiv 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base (C.chart.symm u))
      (mfderiv IQ 𝓘(ℂ,A) base (C.chart.symm u)
        (mfderiv IQ IQ C.chart.symm u (chartHiggs θ C u b))) = (0 : B)
    rw [chartHiggs_inverse_transport θ C he hu,hq,vertical b]
    exact (mfderiv 𝓘(ℂ,A) 𝓘(ℂ,B) ρ (base q)).map_zero
  have zero : lieBracket ℂ (fun w => P w (μC w)) (fun w => P w (νC w)) u = 0 := by
    rw [lieBracket_apply_eq_of_stationary hP (diff μ hμ) (diff ν hν)
      (stationary μ hμ (νC u)) (stationary ν hν (μC u))]
    exact configurationHiggs_lieBracket_in_chart charts cover act acts hol hn h₂ κ θ
      represented descends C hC hu (μC u) (νC u)
  let V : (y : Orbit) → TangentSpace IQ y := fun y => θ y (μ (base y))
  let W : (y : Orbit) → TangentSpace IQ y := fun y => θ y (ν (base y))
  have hV : MDifferentiableAt IQ (𝓘(ℂ,U)).tangent (fun y => (V y : TangentBundle IQ Orbit)) (C.chart.symm u) := by
    rw [hq]
    exact configurationHiggs_tangentSection_mdifferentiableAt charts cover act acts hol hn h₂ κ θ
      represented descends (μ ∘ base) q (hμ.comp q hbase)
  have hW : MDifferentiableAt IQ (𝓘(ℂ,U)).tangent (fun y => (W y : TangentBundle IQ Orbit)) (C.chart.symm u) := by
    rw [hq]
    exact configurationHiggs_tangentSection_mdifferentiableAt charts cover act acts hol hn h₂ κ θ
      represented descends (ν ∘ base) q (hν.comp q hbase)
  have smooth : ContMDiffAt IQ IQ n C.chart.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IQ) (n := n) q) hu
  have hMin : minSmoothness ℂ 2 ≤ n := by simpa using h₂
  letI : IsManifold IQ (minSmoothness ℂ 2) Orbit := IsManifold.of_le hMin
  have pull := mpullback_mlieBracket hV hW smooth hMin
  have inv (w : U) (hw : w ∈ C.chart.target) :
      (mfderiv IQ IQ C.chart.symm w).IsInvertible := ⟨he.symm.mfderiv hw,rfl⟩
  have eqV : mpullback IQ IQ C.chart.symm V =ᶠ[𝓝 u] fun w => P w (μC w) := by
    filter_upwards [C.chart.open_target.mem_nhds hu] with w hw
    exact (inv w hw).inverse_apply_eq.mpr (chartHiggs_inverse_transport θ C he hw (μC w)).symm
  have eqW : mpullback IQ IQ C.chart.symm W =ᶠ[𝓝 u] fun w => P w (νC w) := by
    filter_upwards [C.chart.open_target.mem_nhds hu] with w hw
    exact (inv w hw).inverse_apply_eq.mpr (chartHiggs_inverse_transport θ C he hw (νC w)).symm
  rw [mlieBracket,mlieBracketWithin_eq_lieBracketWithin] at pull
  erw [lieBracketWithin_univ,
    eqV.lieBracket_vectorField_eq eqW,zero] at pull
  have eq := (inv u hu).inverse_apply_eq.mp pull
  change mlieBracket IQ V W (C.chart.symm u) = mfderiv IQ IQ C.chart.symm u 0 at eq
  rw [hq] at eq
  exact eq.trans (mfderiv IQ IQ C.chart.symm u).map_zero


include acts hol h₂ represented in
/-- The field constructed from the configuration formula has zero
Higgs bracket when its tangent representatives lie over fixed base
points. In this formulation both descent and verticality follow from
the representative data. -/
theorem descendedConfigurationHiggs_mlieBracket_eq_zero [CompleteSpace U]
    {S A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [TopologicalSpace S] [ChartedSpace A S]
    (base : Orbit → S)
    (gauge : ∀ (g : G) (x : Subtype solution) (b : B), ∃ d : SolutionCurveAt (E := H × K) (g • x),
      (π ∘ d.curve =ᶠ[𝓝 (0 : ℂ)] fun _ => π (g • x)) ∧
      configurationHiggsLinear κ (g • x).val b =
        (show H × K from mfderiv 𝓘(ℂ,H × K) 𝓘(ℂ,H × K) (act g) x.val
          (configurationHiggsLinear κ x.val b)) + d.velocity)
    (verticalRep : ∀ (x : Subtype solution) (b : B),
      ∃ a : OrbitTangentRepresentative (G := G) x (configurationHiggsLinear κ x.val b),
        base ∘ π ∘ a.path.curve =ᶠ[𝓝 (0 : ℂ)] fun _ => base (π x))
    (μ ν : S → B) (q : Orbit)
    (hμ : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) μ (base q))
    (hν : MDifferentiableAt 𝓘(ℂ,A) 𝓘(ℂ,B) ν (base q)) :
    letI := manifoldOrbitChartedSpace charts cover
    letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
    letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
    let Θ := descendedOrbitLinearField charts cover act acts hol hn
      (fun x => configurationHiggsLinear κ x.val) represented gauge
    MDifferentiableAt IQ 𝓘(ℂ,A) base q →
    mlieBracket IQ (fun y => Θ y (μ (base y))) (fun y => Θ y (ν (base y))) q = 0 := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  let Θ := descendedOrbitLinearField charts cover act acts hol hn
    (fun x => configurationHiggsLinear κ x.val) represented gauge
  change MDifferentiableAt IQ 𝓘(ℂ,A) base q →
    mlieBracket IQ (fun y => Θ y (μ (base y))) (fun y => Θ y (ν (base y))) q = 0
  intro hbase
  apply configurationHiggs_mlieBracket_eq_zero charts cover act acts hol hn h₂ κ Θ represented
    (fun x b => (descendedOrbitLinearField_mk charts cover act acts hol hn
      (fun y => configurationHiggsLinear κ y.val) represented gauge x b).symm) base μ ν q hμ hν hbase
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  intro b
  obtain ⟨a,ha⟩ := verticalRep x b
  change mfderiv IQ 𝓘(ℂ,A) base (π x)
    (orbitDifferentialAt charts cover act acts hol hn x (configurationHiggsLinear κ x.val b)) = (0 : A)
  exact a.projection_vertical charts cover act acts hol hn base hbase ha

end Brackets



end NonlinearHodge.PaperGeometry.HitchinSlice
