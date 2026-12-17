import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinQuotientInvolution
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Tangents represented by curves in the regular Hitchin quotient -/

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {G M E U : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  {solution : M → Prop} [MulAction G (Subtype solution)]
  {n : WithTop ℕ∞}

local notation "Orbit" => MulAction.orbitRel.Quotient G (Subtype solution)
local notation "π" => orbitMk (G := G) (X := Subtype solution)
local notation "IM" => 𝓘(ℂ,E)
local notation "IQ" => 𝓘(ℂ,U)
local notation "IT" => 𝓘(ℂ,ℂ)

variable (charts : MulAction.orbitRel.Quotient G (Subtype solution) → ManifoldOrbitChart (E := E) n G solution U)
  (cover : ∀ q, q ∈ (charts q).chart.source)
  (act : G → M → M)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) x)
  (hn : 1 ≤ n)

include acts hol hn in
/-- A regular quotient chart extends the orbit projection to a
differentiable map on ambient configurations near any solution. -/
theorem exists_mdifferentiable_orbitExtensionAt (x : Subtype solution) :
    letI := manifoldOrbitChartedSpace charts cover
    ∃ p : M → Orbit, MDifferentiableAt IM IQ p x.val ∧
      (p ∘ Subtype.val =ᶠ[𝓝 x] π) := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  let q := π x
  let C := charts q
  let u := C.chart q
  have qC : q ∈ C.chart.source := cover q
  have hu : u ∈ C.chart.target := C.chart.map_source qC
  let y := C.lift u
  have same : π y = π x := (C.represents u hu).trans (C.chart.left_inv qC)
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' same))
  change g • x = y at hg
  have moved : ContMDiffAt IM IM n (act g) x.val := hol g x.val
  have lim : Tendsto (fun z : Subtype solution => g • z) (𝓝 x) (𝓝 y) := by
    rw [← hg]
    apply tendsto_subtype_rng.2
    simp only [acts]
    exact moved.continuousAt.comp continuous_subtype_val.continuousAt
  have hgval : act g x.val = y.val := by
    rw [← acts,hg]
  have atLabel : C.label y.val = u := by
    have sameLabel := (C.label_germ u hu).self_of_nhds
    change C.chart (π y) = C.label y.val at sameLabel
    rw [same] at sameLabel
    exact sameLabel.symm
  let p := C.chart.symm ∘ C.label ∘ act g
  refine ⟨p,?_,?_⟩
  · have Cmem : C.chart ∈ atlas U Orbit := mem_range_self q
    have hlabel : MDifferentiableAt IM IQ C.label (act g x.val) := by
      rw [hgval]
      exact (C.label_smooth u hu).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
    have hinv : MDifferentiableAt IQ IQ C.chart.symm (C.label (act g x.val)) :=
      mdifferentiableAt_atlas_symm Cmem (by rwa [hgval,atLabel])
    have hmid : MDifferentiableAt IM IQ (C.label ∘ act g) x.val :=
      hlabel.comp (I' := IM) x.val (moved.mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn))
    exact hinv.comp (I' := IQ) x.val hmid
  · have near : ∀ᶠ z in 𝓝 x, π z ∈ C.chart.source :=
      continuous_orbitMk.continuousAt (C.chart.open_source.mem_nhds qC)
    filter_upwards [near,lim.eventually (C.label_germ u hu)] with z hz hlabel
    have repr : π (g • z) = π z := orbitMk_eq_of_smul (rfl : g • z = g • z)
    change C.chart.symm (C.label (act g z.val)) = π z
    rw [← acts,← hlabel,repr,C.chart.left_inv hz]

/-- Compute the quotient differential using an ambient extension.
Its application to velocities of solution curves is independent of
this choice. -/
def orbitDifferentialAt (x : Subtype solution) : E →L[ℂ] U := by
  letI := manifoldOrbitChartedSpace charts cover
  let p := (exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x).choose
  exact mfderiv IM IQ p x.val

/-- A solution-valued curve whose ambient map is differentiable at
the origin. Its velocity is the derivative evaluated at (1). -/
structure SolutionCurveAt (x : Subtype solution) where
  curve : ℂ → Subtype solution
  center : curve 0 = x
  differentiable : MDifferentiableAt IT IM (Subtype.val ∘ curve) 0

namespace SolutionCurveAt

variable {x : Subtype solution} (c : SolutionCurveAt (E := E) x)

def velocity : E := mfderiv IT IM (Subtype.val ∘ c.curve) (0 : ℂ) (1 : ℂ)

theorem tendsto_center : Tendsto c.curve (𝓝 0) (𝓝 x) := by
  have h : Tendsto c.curve (𝓝 0) (𝓝 (c.curve 0)) :=
    tendsto_subtype_rng.2 c.differentiable.continuousAt
  simpa only [c.center] using h

/-- The derivative through the actual orbit map is computed by any
ambient extension agreeing with it on the germ of the solution locus. -/
theorem projected_derivative_of_extension
    [ChartedSpace U Orbit] {p : M → Orbit}
    (hp : MDifferentiableAt IM IQ p x.val) (germ : p ∘ Subtype.val =ᶠ[𝓝 x] π) :
    HasMFDerivAt IT IQ (π ∘ c.curve) 0
      ((mfderiv IM IQ p x.val).comp (mfderiv IT IM (Subtype.val ∘ c.curve) 0)) := by
  have hbase : (Subtype.val ∘ c.curve) 0 = x.val := congrArg Subtype.val c.center
  have hc := c.tendsto_center
  have hp' : MDifferentiableAt IM IQ p ((Subtype.val ∘ c.curve) 0) := hbase ▸ hp
  have h := hp'.hasMFDerivAt.comp 0 c.differentiable.hasMFDerivAt
  have eq : π ∘ c.curve =ᶠ[𝓝 0] p ∘ Subtype.val ∘ c.curve := by
    filter_upwards [hc.eventually germ] with t ht
    exact ht.symm
  let D : M → E →L[ℂ] U := fun z => mfderiv IM IQ p z
  have d := congrArg D hbase
  change (mfderiv IM IQ p ((Subtype.val ∘ c.curve) 0) : E →L[ℂ] U) = mfderiv IM IQ p x.val at d
  rw [← d]
  exact h.congr_of_eventuallyEq eq

include acts hol hn in
/-- The regular orbit tangent depends only on the ambient velocity of
a solution-valued representative. -/
theorem same_projected_velocity
    (d : SolutionCurveAt (E := E) x) (same : c.velocity = d.velocity) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IT IQ (π ∘ c.curve) (0 : ℂ) (1 : ℂ) = mfderiv IT IQ (π ∘ d.curve) (0 : ℂ) (1 : ℂ) := by
  letI := manifoldOrbitChartedSpace charts cover
  obtain ⟨p,hp,hg⟩ := exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x
  rw [(c.projected_derivative_of_extension hp hg).mfderiv,
    (d.projected_derivative_of_extension hp hg).mfderiv]
  change mfderiv IM IQ p x.val c.velocity = mfderiv IM IQ p x.val d.velocity
  rw [same]

/-- The choice of ambient extension disappears on a solution velocity. -/
theorem orbitDifferentialAt_velocity :
    letI := manifoldOrbitChartedSpace charts cover
    orbitDifferentialAt charts cover act acts hol hn x c.velocity =
      mfderiv IT IQ (π ∘ c.curve) (0 : ℂ) (1 : ℂ) := by
  letI := manifoldOrbitChartedSpace charts cover
  let h := exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x
  rw [(c.projected_derivative_of_extension h.choose_spec.1 h.choose_spec.2).mfderiv]
  rfl

/-- Ambient and quotient maps agreeing on the solution germ have
the same derivative on a velocity represented by a solution curve. -/
theorem projected_chain_rule {L : M → U} {p : Orbit → U}
    (hL : MDifferentiableAt IM IQ L x.val)
    (hp : letI := manifoldOrbitChartedSpace charts cover
      MDifferentiableAt IQ IQ p (π x))
    (germ : p ∘ π =ᶠ[𝓝 x] L ∘ Subtype.val) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ p (π x) (orbitDifferentialAt charts cover act acts hol hn x c.velocity) =
      mfderiv IM IQ L x.val c.velocity := by
  letI := manifoldOrbitChartedSpace charts cover
  let h := exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x
  have hd := (c.projected_derivative_of_extension h.choose_spec.1 h.choose_spec.2).mdifferentiableAt
  have he : MDifferentiableAt IQ IQ p ((π ∘ c.curve) 0) := by
    have hq : (π ∘ c.curve) 0 = π x := congrArg π c.center
    rw [hq]
    exact hp
  have hlabel : MDifferentiableAt IM IQ L ((Subtype.val ∘ c.curve) 0) := by
    have hx : (Subtype.val ∘ c.curve) 0 = x.val := congrArg Subtype.val c.center
    rw [hx]
    exact hL
  have same : p ∘ π ∘ c.curve =ᶠ[𝓝 0] L ∘ Subtype.val ∘ c.curve :=
    c.tendsto_center.eventually germ
  have left := he.hasMFDerivAt.comp 0 hd.hasMFDerivAt
  have right := hlabel.hasMFDerivAt.comp 0 c.differentiable.hasMFDerivAt
  have eq := congrArg (fun f : ℂ →L[ℂ] U => f 1) (hasMFDerivAt_unique left (right.congr_of_eventuallyEq same))
  rw [c.orbitDifferentialAt_velocity charts cover act acts hol hn]
  let h₁ : Orbit → U := fun q => mfderiv IQ IQ p q (mfderiv IT IQ (π ∘ c.curve) 0 (1 : ℂ))
  let h₂ : M → U := fun z => mfderiv IM IQ L z c.velocity
  change h₁ ((π ∘ c.curve) 0) = h₂ ((Subtype.val ∘ c.curve) 0) at eq
  exact (congrArg h₁ (congrArg π c.center)).symm.trans (eq.trans (congrArg h₂ (congrArg Subtype.val c.center)))

/-- The local coordinate of a projected tangent is the derivative
of the ambient label along the same solution curve. -/
theorem chart_orbitDifferentialAt_velocity
    (C : ManifoldOrbitChart (E := E) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) (d : SolutionCurveAt (E := E) (C.lift u))
    (hC : ∃ q, C = charts q) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ C.chart (π (C.lift u))
      (orbitDifferentialAt charts cover act acts hol hn (C.lift u) d.velocity) =
      mfderiv IM IQ C.label (C.lift u).val d.velocity := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  have Cmem : C.chart ∈ atlas U Orbit := by
    obtain ⟨q,rfl⟩ := hC
    exact mem_range_self q
  have hsource : π (C.lift u) ∈ C.chart.source := by
    rw [C.represents u hu]
    exact C.chart.map_target hu
  exact d.projected_chain_rule charts cover act acts hol hn
    ((C.label_smooth u hu).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn))
    (mdifferentiableAt_atlas Cmem hsource) (C.label_germ u hu)

/-- A velocity represented by a curve in a fixed orbit is killed by
the quotient differential. -/
theorem orbitDifferentialAt_eq_zero_of_constant_projection
    (vertical : (π ∘ c.curve) =ᶠ[𝓝 (0 : ℂ)] fun _ => π x) :
    orbitDifferentialAt charts cover act acts hol hn x c.velocity = 0 := by
  letI := manifoldOrbitChartedSpace charts cover
  rw [c.orbitDifferentialAt_velocity charts cover act acts hol hn]
  have h : HasMFDerivAt IT IQ (π ∘ c.curve) 0 0 :=
    (hasMFDerivAt_const (I := IT) (I' := IQ) (π x) (0 : ℂ)).congr_of_eventuallyEq vertical
  rw [h.mfderiv]
  rfl

/-- Apply the local slice lift to a complex coordinate line. -/
def ofSlice (C : ManifoldOrbitChart (E := E) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) (w : U) : SolutionCurveAt (E := E) (C.lift u) := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  let line : ℂ → U := fun t => u + L t
  have h₀ : line 0 = u := by simp [line]
  have hline : MDifferentiableAt IT IQ line (0 : ℂ) :=
    (L.hasFDerivAt.const_add u).hasMFDerivAt.mdifferentiableAt
  have hLift : MDifferentiableAt IQ IM (Subtype.val ∘ C.lift) (line 0) :=
    h₀ ▸ (C.lift_smooth u hu).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  exact ⟨C.lift ∘ line,congrArg C.lift h₀,hLift.comp 0 hline⟩

theorem ofSlice_velocity (C : ManifoldOrbitChart (E := E) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) (w : U) :
    (ofSlice hn C hu w).velocity = mfderiv IQ IM (Subtype.val ∘ C.lift) u w := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  let line : ℂ → U := fun t => u + L t
  change mfderiv IT IM ((Subtype.val ∘ C.lift) ∘ line) (0 : ℂ) (1 : ℂ) = _
  have h₀ : line 0 = u := by simp [line]
  have hl : HasMFDerivAt IT IQ line 0 L := (L.hasFDerivAt.const_add u).hasMFDerivAt
  have hLift : MDifferentiableAt IQ IM (Subtype.val ∘ C.lift) (line 0) :=
    h₀ ▸ (C.lift_smooth u hu).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  rw [mfderiv_comp 0 hLift hl.mdifferentiableAt,hl.mfderiv]
  have eq : L 1 = w := one_smul ℂ w
  change mfderiv IQ IM (Subtype.val ∘ C.lift) (line 0) (L 1) = _
  rw [eq]
  exact congrArg (fun z : U => mfderiv IQ IM (Subtype.val ∘ C.lift) z w) h₀

/-- A curve in the gauge group acts on a single configuration; it
gives an infinitesimal gauge velocity in the solution space. -/
def ofGaugePath (g : ℂ → G) (start : g 0 = 1)
    (smooth : MDifferentiableAt IT IM (fun t => (g t • x : Subtype solution).val) 0) :
    SolutionCurveAt (E := E) x where
  curve t := g t • x
  center := by rw [start,one_smul]
  differentiable := smooth

theorem ofGaugePath_constant (g : ℂ → G) (start : g 0 = 1)
    (smooth : MDifferentiableAt IT IM (fun t => (g t • x : Subtype solution).val) 0) :
    (π ∘ (ofGaugePath g start smooth).curve) =ᶠ[𝓝 (0 : ℂ)] fun _ => π x :=
  Eventually.of_forall fun _ => orbitMk_eq_of_smul rfl

variable {σ : G ≃* G} (R : SolutionInvolution (E := E) n solution σ)

/-- Reflect a solution curve using the ambient involution. -/
def reflected : SolutionCurveAt (E := E) (R.onSolution x) where
  curve := R.onSolution ∘ c.curve
  center := congrArg R.onSolution c.center
  differentiable :=
    (R.holomorphic ((Subtype.val ∘ c.curve) 0)).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn) |>.comp 0 c.differentiable

theorem reflected_velocity :
    (c.reflected hn R).velocity = mfderiv IM IM R.reflect x.val c.velocity := by
  change mfderiv IT IM (R.reflect ∘ (Subtype.val ∘ c.curve)) (0 : ℂ) (1 : ℂ) = _
  rw [mfderiv_comp _ ((R.holomorphic _).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)) c.differentiable]
  change mfderiv IM IM R.reflect (c.curve 0).val c.velocity = mfderiv IM IM R.reflect x.val c.velocity
  exact congrArg (fun z : M => mfderiv IM IM R.reflect z c.velocity) (congrArg Subtype.val c.center)

/-- Reflecting a configuration curve computes the differential of the
global involution of the regular orbit space. -/
theorem reflected_orbitDifferential :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ R.onOrbit (π x) (orbitDifferentialAt charts cover act acts hol hn x c.velocity) =
      orbitDifferentialAt charts cover act acts hol hn (R.onSolution x) (c.reflected hn R).velocity := by
  letI := manifoldOrbitChartedSpace charts cover
  let h := exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x
  have hc := (c.projected_derivative_of_extension h.choose_spec.1 h.choose_spec.2).mdifferentiableAt
  have hr : MDifferentiableAt IQ IQ R.onOrbit ((π ∘ c.curve) 0) :=
    ((R.onRegularOrbit act acts hol charts cover).contMDiff _).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  rw [c.orbitDifferentialAt_velocity charts cover act acts hol hn,
    (c.reflected hn R).orbitDifferentialAt_velocity charts cover act acts hol hn]
  have eq : π ∘ (c.reflected hn R).curve = R.onOrbit ∘ (π ∘ c.curve) :=
    funext fun t => (R.onOrbit_mk (c.curve t)).symm
  rw [eq,mfderiv_comp 0 hr hc]
  let w := mfderiv IT IQ (π ∘ c.curve) (0 : ℂ) (1 : ℂ)
  change mfderiv IQ IQ R.onOrbit (π x) w = mfderiv IQ IQ R.onOrbit (π (c.curve 0)) w
  exact congrArg (fun q : Orbit => mfderiv IQ IQ R.onOrbit q w) (congrArg π c.center).symm

/-- Acting by one fixed gauge transformation transports the ambient
velocity and leaves its projection to the quotient unchanged. -/
theorem gauge_transport_orbitDifferential (g : G) :
    orbitDifferentialAt charts cover act acts hol hn (g • x)
      (mfderiv IM IM (act g) x.val c.velocity) =
    orbitDifferentialAt charts cover act acts hol hn x c.velocity := by
  letI := manifoldOrbitChartedSpace charts cover
  let path : ℂ → Subtype solution := fun t => g • c.curve t
  have related : Subtype.val ∘ path = act g ∘ Subtype.val ∘ c.curve :=
    funext fun t => acts g (c.curve t)
  have ambient : MDifferentiableAt IM IM (act g) ((Subtype.val ∘ c.curve) 0) :=
    (hol g _).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn)
  let d : SolutionCurveAt (E := E) (g • x) :=
    ⟨path,congrArg (fun y => g • y) c.center,related ▸ ambient.comp 0 c.differentiable⟩
  have vel : d.velocity = mfderiv IM IM (act g) x.val c.velocity := by
    change mfderiv IT IM (Subtype.val ∘ path) (0 : ℂ) (1 : ℂ) = _
    rw [related,mfderiv_comp 0 ambient c.differentiable]
    change mfderiv IM IM (act g) (c.curve 0).val c.velocity =
      mfderiv IM IM (act g) x.val c.velocity
    exact congrArg (fun z : M => mfderiv IM IM (act g) z c.velocity) (congrArg Subtype.val c.center)
  rw [← vel,d.orbitDifferentialAt_velocity charts cover act acts hol hn,
    c.orbitDifferentialAt_velocity charts cover act acts hol hn]
  have eq : π ∘ d.curve = π ∘ c.curve :=
    funext fun t => orbitMk_eq_of_smul (rfl : g • c.curve t = d.curve t)
  rw [eq]

end SolutionCurveAt

/-- A representative of an ambient tangent modulo a velocity in the
gauge orbit. Both terms are velocities of actual configuration curves. -/
structure OrbitTangentRepresentative (x : Subtype solution) (v : E) where
  path : SolutionCurveAt (E := E) x
  gauge : SolutionCurveAt (E := E) x
  decomposition : v = path.velocity + gauge.velocity
  gauge_constant : (π ∘ gauge.curve) =ᶠ[𝓝 (0 : ℂ)] fun _ => π x

namespace OrbitTangentRepresentative

variable {x : Subtype solution} {v : E} (a : OrbitTangentRepresentative (G := G) x v)

/-- The usual slice decomposition into a lifted tangent and an
infinitesimal gauge motion supplies an actual quotient representative. -/
def ofSliceAndGauge (C : ManifoldOrbitChart (E := E) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) (w : U)
    (g : ℂ → G) (start : g 0 = 1)
    (smooth : MDifferentiableAt IT IM (fun t => (g t • C.lift u : Subtype solution).val) 0)
    (decomposition : v = (show E from mfderiv IQ IM (Subtype.val ∘ C.lift) u w) +
      (show E from mfderiv IT IM (fun t => (g t • C.lift u : Subtype solution).val) (0 : ℂ) (1 : ℂ))) :
    OrbitTangentRepresentative (G := G) (C.lift u) v where
  path := SolutionCurveAt.ofSlice hn C hu w
  gauge := SolutionCurveAt.ofGaugePath g start smooth
  decomposition := by
    rw [SolutionCurveAt.ofSlice_velocity]
    exact decomposition
  gauge_constant := SolutionCurveAt.ofGaugePath_constant g start smooth

theorem projection :
    orbitDifferentialAt charts cover act acts hol hn x v =
      orbitDifferentialAt charts cover act acts hol hn x a.path.velocity := by
  let L := orbitDifferentialAt charts cover act acts hol hn x
  calc
    L v = L (a.path.velocity + a.gauge.velocity) := congrArg L a.decomposition
    _ = L a.path.velocity := by
      rw [map_add]
      have hz : L a.gauge.velocity = 0 :=
        a.gauge.orbitDifferentialAt_eq_zero_of_constant_projection charts cover act acts hol hn a.gauge_constant
      rw [hz,add_zero]

include a in
/-- The projected chain rule also computes the derivative on a
representative containing an infinitesimal gauge term. -/
theorem projected_chain_rule {L : M → U} {p : Orbit → U}
    (hL : MDifferentiableAt IM IQ L x.val)
    (hp : letI := manifoldOrbitChartedSpace charts cover
      MDifferentiableAt IQ IQ p (π x))
    (germ : p ∘ π =ᶠ[𝓝 x] L ∘ Subtype.val) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ p (π x) (orbitDifferentialAt charts cover act acts hol hn x v) =
      mfderiv IM IQ L x.val v := by
  letI := manifoldOrbitChartedSpace charts cover
  let P := orbitDifferentialAt charts cover act acts hol hn x
  let A : U →L[ℂ] U := mfderiv IQ IQ p (π x)
  let D : E →L[ℂ] U := mfderiv IM IQ L x.val
  change A (P v) = D v
  calc
    A (P v) = A (P (a.path.velocity + a.gauge.velocity)) :=
      congrArg (A ∘ P) a.decomposition
    _ = D a.path.velocity + D a.gauge.velocity := by
      rw [map_add P,map_add A]
      exact congrArg₂ (· + ·)
        (a.path.projected_chain_rule charts cover act acts hol hn hL hp germ)
        (a.gauge.projected_chain_rule charts cover act acts hol hn hL hp germ)
    _ = D v := ((congrArg D a.decomposition).trans (map_add D _ _)).symm

/-- The derivative of the label computes the represented tangent in
the quotient chart, including in the presence of an infinitesimal
gauge correction. -/
theorem chart_projection
    (C : ManifoldOrbitChart (E := E) n G solution U)
    {u : U} (hu : u ∈ C.chart.target) (rep : OrbitTangentRepresentative (G := G) (C.lift u) v)
    (hC : ∃ q, C = charts q) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ C.chart (π (C.lift u)) (orbitDifferentialAt charts cover act acts hol hn (C.lift u) v) =
      mfderiv IM IQ C.label (C.lift u).val v := by
  letI := manifoldOrbitChartedSpace charts cover
  letI : IsManifold IQ n Orbit := manifoldOrbit_isManifold act acts hol charts cover
  letI : IsManifold IQ 1 Orbit := IsManifold.of_le hn
  have Cmem : C.chart ∈ atlas U Orbit := by
    obtain ⟨q,rfl⟩ := hC
    exact mem_range_self q
  have hsource : π (C.lift u) ∈ C.chart.source := by
    rw [C.represents u hu]
    exact C.chart.map_target hu
  exact rep.projected_chain_rule charts cover act acts hol hn
    ((C.label_smooth u hu).mdifferentiableAt (ENat.one_le_iff_ne_zero_withTop.mp hn))
    (mdifferentiableAt_atlas Cmem hsource) (C.label_germ u hu)

/-- Reflect the representative and its infinitesimal gauge term. -/
def reflected {σ : G ≃* G} (R : SolutionInvolution (E := E) n solution σ) :
    OrbitTangentRepresentative (G := G) (R.onSolution x) (show E from mfderiv IM IM R.reflect x.val v) where
  path := a.path.reflected hn R
  gauge := a.gauge.reflected hn R
  decomposition := by
    rw [a.path.reflected_velocity hn R,a.gauge.reflected_velocity hn R]
    let D : E →L[ℂ] E := mfderiv IM IM R.reflect x.val
    change D v = D a.path.velocity + D a.gauge.velocity
    exact (congrArg D a.decomposition).trans (map_add D _ _)
  gauge_constant := by
    filter_upwards [a.gauge_constant] with t ht
    change π (R.onSolution (a.gauge.curve t)) = π (R.onSolution x)
    rw [← R.onOrbit_mk,← R.onOrbit_mk]
    exact congrArg R.onOrbit ht

include a in
/-- Reflection carries the ambient differential on representatives
to the actual tangent map of the orbit involution. -/
theorem reflected_projection {σ : G ≃* G} (R : SolutionInvolution (E := E) n solution σ) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ IQ R.onOrbit (π x) (orbitDifferentialAt charts cover act acts hol hn x v) =
      orbitDifferentialAt charts cover act acts hol hn (R.onSolution x)
        (mfderiv IM IM R.reflect x.val v) := by
  letI := manifoldOrbitChartedSpace charts cover
  rw [a.projection charts cover act acts hol hn,(a.reflected hn R).projection charts cover act acts hol hn]
  exact a.path.reflected_orbitDifferential charts cover act acts hol hn R

include a in
/-- Gauge transport of the representative does not change the
quotient tangent even when the representative has a gauge term. -/
theorem gauge_transport_projection (g : G) :
    orbitDifferentialAt charts cover act acts hol hn (g • x)
      (mfderiv IM IM (act g) x.val v) =
    orbitDifferentialAt charts cover act acts hol hn x v := by
  let T : E →L[ℂ] E := mfderiv IM IM (act g) x.val
  let aG := orbitDifferentialAt charts cover act acts hol hn (g • x)
  let aX := orbitDifferentialAt charts cover act acts hol hn x
  change aG (T v) = aX v
  calc
    aG (T v) = aG (T (a.path.velocity + a.gauge.velocity)) :=
      congrArg (aG ∘ T) a.decomposition
    _ = aX a.path.velocity + aX a.gauge.velocity := by
      rw [map_add T,map_add aG]
      exact congrArg₂ (· + ·)
        (a.path.gauge_transport_orbitDifferential charts cover act acts hol hn g)
        (a.gauge.gauge_transport_orbitDifferential charts cover act acts hol hn g)
    _ = aX v := ((congrArg aX a.decomposition).trans (map_add aX _ _)).symm

/-- A representative whose slice curve stays over a fixed point of
the base gives a vertical quotient tangent. -/
theorem projection_vertical
    {S B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]
    (base : Orbit → S)
    (base_hol : letI := manifoldOrbitChartedSpace charts cover
      MDifferentiableAt IQ 𝓘(ℂ,B) base (π x))
    (fixed : (base ∘ π ∘ a.path.curve) =ᶠ[𝓝 (0 : ℂ)] fun _ => base (π x)) :
    letI := manifoldOrbitChartedSpace charts cover
    mfderiv IQ 𝓘(ℂ,B) base (π x) (orbitDifferentialAt charts cover act acts hol hn x v) = (0 : B) := by
  letI := manifoldOrbitChartedSpace charts cover
  let h := exists_mdifferentiable_orbitExtensionAt charts cover act acts hol hn x
  have hpath := (a.path.projected_derivative_of_extension h.choose_spec.1 h.choose_spec.2).mdifferentiableAt
  have hq : (π ∘ a.path.curve) 0 = π x := congrArg π a.path.center
  have hb : MDifferentiableAt IQ 𝓘(ℂ,B) base ((π ∘ a.path.curve) 0) := by
    rw [hq]
    exact base_hol
  have zero : HasMFDerivAt IT 𝓘(ℂ,B) (base ∘ π ∘ a.path.curve) 0 0 :=
    (hasMFDerivAt_const (I := IT) (I' := 𝓘(ℂ,B)) (base (π x)) (0 : ℂ)).congr_of_eventuallyEq fixed
  have eq := DFunLike.congr_fun (hasMFDerivAt_unique (hb.hasMFDerivAt.comp 0 hpath.hasMFDerivAt) zero)
    (1 : ℂ)
  rw [a.projection charts cover act acts hol hn,
    a.path.orbitDifferentialAt_velocity charts cover act acts hol hn]
  let w := mfderiv IT IQ (π ∘ a.path.curve) (0 : ℂ) (1 : ℂ)
  change mfderiv IQ 𝓘(ℂ,B) base ((π ∘ a.path.curve) 0) w = (0 : B) at eq
  exact (congrArg (fun y : Orbit => mfderiv IQ 𝓘(ℂ,B) base y w) (congrArg π a.path.center)).symm.trans eq

end OrbitTangentRepresentative

/-- The quotient field reverses sign if its configuration representatives
do. A representative may contain an infinitesimal gauge term. -/
theorem SolutionInvolution.orbitField_reflection_of_representatives
    {B : Type*} {σ : G ≃* G} (R : SolutionInvolution (E := E) n solution σ)
    (ambient : Subtype solution → B → E)
    (θ : Orbit → B → U)
    (reverses : ∀ x b, mfderiv IM IM R.reflect x.val (ambient x b) = -(ambient (R.onSolution x) b))
    (represented : ∀ x b, Nonempty (OrbitTangentRepresentative (G := G) x (ambient x b)))
    (descends : ∀ x b, orbitDifferentialAt charts cover act acts hol hn x (ambient x b) = θ (π x) b) :
    letI := manifoldOrbitChartedSpace charts cover
    ∀ q b, mfderiv IQ IQ R.onOrbit q (θ q b) = -(θ (R.onOrbit q) b) := by
  letI := manifoldOrbitChartedSpace charts cover
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    intro b
    change mfderiv IQ IQ R.onOrbit (π x) (θ (π x) b) = -(θ (R.onOrbit (π x)) b)
    obtain ⟨a⟩ := represented x b
    rw [← descends x b, a.reflected_projection charts cover act acts hol hn R,
      reverses x b,map_neg,descends,R.onOrbit_mk]

section FieldDescent

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  (ambient : Subtype solution → B →L[ℂ] E)
  (represented : ∀ (x : Subtype solution) (b : B),
    Nonempty (OrbitTangentRepresentative (G := G) x (ambient x b)))
  (gauge : ∀ (g : G) (x : Subtype solution) (b : B), ∃ c : SolutionCurveAt (E := E) (g • x),
    (orbitMk (G := G) ∘ c.curve =ᶠ[𝓝 (0 : ℂ)] fun _ => orbitMk (G := G) (g • x)) ∧
    ambient (g • x) b =
      (show E from mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (act g) x.val (ambient x b)) + c.velocity)

/-- A represented linear field on configurations descends to the
regular quotient if gauge transport preserves the field modulo
infinitesimal gauge. -/
def descendedOrbitLinearField : Orbit → B →L[ℂ] U := by
  refine Quotient.lift (fun x => (orbitDifferentialAt charts cover act acts hol hn x).comp (ambient x)) ?_
  intro x y hyx
  obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hyx)
  apply ContinuousLinearMap.ext
  intro b
  obtain ⟨a⟩ := represented y b
  obtain ⟨d,constant,eq⟩ := gauge g y b
  let L := orbitDifferentialAt charts cover act acts hol hn (g • y)
  let T : E →L[ℂ] E := mfderiv IM IM (act g) y.val
  change L (ambient (g • y) b) = orbitDifferentialAt charts cover act acts hol hn y (ambient y b)
  change ambient (g • y) b = T (ambient y b) + d.velocity at eq
  rw [eq,map_add,d.orbitDifferentialAt_eq_zero_of_constant_projection charts cover act acts hol hn
    constant,add_zero]
  exact a.gauge_transport_projection charts cover act acts hol hn g

@[simp] theorem descendedOrbitLinearField_mk (x : Subtype solution) (b : B) :
    descendedOrbitLinearField charts cover act acts hol hn ambient represented gauge (π x) b =
      orbitDifferentialAt charts cover act acts hol hn x (ambient x b) := rfl

end FieldDescent

end NonlinearHodge.PaperGeometry.HitchinSlice
