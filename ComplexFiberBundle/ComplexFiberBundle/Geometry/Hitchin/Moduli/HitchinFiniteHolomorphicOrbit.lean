import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinFiniteOrbitSlice
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinManifoldOrbit

/-! # Biholomorphic overlap lifts for finite stabilizer slices -/

noncomputable section

set_option quotPrecheck false

open Filter Set
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.HitchinSlice

variable {Q M E U V : Type*} [Group Q]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {solution : M → Prop} [MulAction Q (Subtype solution)]

/-- The local product at a point of a slice, including the label used
on the ambient configuration manifold. -/
structure HolomorphicSliceAt (n : WithTop ℕ∞) (Q : Type*) [Group Q] [TopologicalSpace Q]
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (solution : M → Prop) [MulAction Q (Subtype solution)]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] (u : U) where
  slice : U → Subtype solution
  coordinates : Subtype solution → Q × U
  label : M → U
  slice_holomorphic : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (Subtype.val ∘ slice) u
  label_holomorphic : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n label (slice u : M)
  label_eq : ∀ᶠ z in 𝓝 (slice u), (coordinates z).2 = label (z : M)
  continuous_coordinates : ContinuousAt coordinates (slice u)
  left : ∀ᶠ z in 𝓝 (slice u), (coordinates z).1 • slice (coordinates z).2 = z
  right : ∀ᶠ p : Q × U in 𝓝 ((1 : Q),u), coordinates (p.1 • slice p.2) = p

section Overlap

variable [TopologicalSpace Q] [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)]
  {n : WithTop ℕ∞} {u : U} {v : V}
  (P : HolomorphicSliceAt (E := E) n Q solution u) (R : HolomorphicSliceAt (E := E) n Q solution v)
  (act : Q → M → M)
  (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
  (hol : ∀ g x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) x)
  (g : Q) (same : g • P.slice u = R.slice v)

omit [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)] in
private theorem HolomorphicSliceAt.continuous_slice : ContinuousAt P.slice u :=
  tendsto_subtype_rng.2 P.slice_holomorphic.continuousAt

omit [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)] in
private theorem HolomorphicSliceAt.coordinates_slice : P.coordinates (P.slice u) = (1,u) := by
  simpa only [one_smul] using P.right.self_of_nhds

include same in
omit [IsTopologicalGroup Q] in
private theorem move_tendsto : Tendsto (fun w => g • P.slice w) (𝓝 u) (𝓝 (R.slice v)) := by
  rw [← same]
  exact (continuous_const_smul g).continuousAt.tendsto.comp P.continuous_slice

/-- The lift of the quotient transition, using a fixed transporter at
the overlap point and the target slice label. -/
def HolomorphicSliceAt.transition : U → V := fun w =>
  R.label (act g (P.slice w).val)

local notation "F" => P.transition R act g
local notation "gauge" => (fun w => (R.coordinates (g • P.slice w)).1)

include acts hol same in
omit [IsTopologicalGroup Q] in
private theorem transition_data :
    F u = v ∧ ContDiffAt ℂ n F u ∧
      (∀ᶠ w in 𝓝 u, gauge w • R.slice (F w) = g • P.slice w) ∧
      Tendsto gauge (𝓝 u) (𝓝 (1 : Q)) := by
  have near := move_tendsto P R g same
  have pos : act g (P.slice u).val = (R.slice v).val :=
    (acts g (P.slice u)).symm.trans (congrArg Subtype.val same)
  have point : F u = v := by
    change R.label (act g (P.slice u).val) = v
    rw [pos, ← R.label_eq.self_of_nhds, R.coordinates_slice]
  have hd : ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (act g ∘ Subtype.val ∘ P.slice) u :=
    (hol g (P.slice u).val).comp u P.slice_holomorphic
  have smooth : ContDiffAt ℂ n F u :=
    ((pos.symm ▸ R.label_holomorphic : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V) n R.label
      (act g (P.slice u).val)).comp u hd).contDiffAt
  have relation : ∀ᶠ w in 𝓝 u, gauge w • R.slice (F w) = g • P.slice w := by
    filter_upwards [near.eventually R.left, near.eventually R.label_eq] with w hw hl
    have e : (R.coordinates (g • P.slice w)).2 = F w := hl.trans (congrArg R.label (acts g (P.slice w)))
    rwa [e] at hw
  have coord := R.continuous_coordinates.tendsto.comp near
  rw [R.coordinates_slice] at coord
  exact ⟨point,smooth,relation,continuousAt_fst.tendsto.comp coord⟩

include acts hol same in
private theorem transition_leftInverse :
    R.transition P act g⁻¹ ∘ F =ᶠ[𝓝 u] id := by
  obtain ⟨center,smooth,relation,hgauge⟩ := transition_data P R act acts hol g same
  have ginv : g⁻¹ • R.slice v = P.slice u := by rw [← same, inv_smul_smul]
  have nearF : Tendsto F (𝓝 u) (𝓝 v) := by
    simpa only [center] using smooth.continuousAt.tendsto
  have nearBack := (move_tendsto R P g⁻¹ ginv).comp nearF
  let h : U → Q := fun w => g⁻¹ * (gauge w)⁻¹ * g
  have nearH : Tendsto h (𝓝 u) (𝓝 (1 : Q)) := by
    simpa only [inv_one, mul_one, inv_mul_cancel] using
      (((tendsto_const_nhds (x := g⁻¹)).mul hgauge.inv).mul (tendsto_const_nhds (x := g)))
  have nearProduct : Tendsto (fun w => (h w,w)) (𝓝 u) (𝓝 ((1 : Q),u)) :=
    nearH.prodMk_nhds tendsto_id
  filter_upwards [relation,nearBack.eventually P.label_eq,nearProduct.eventually P.right]
    with w hw hl hr
  have shifted : g⁻¹ • R.slice (F w) = h w • P.slice w := by
    have e := congrArg (fun z : Subtype solution => (g⁻¹ * (gauge w)⁻¹) • z) hw
    simpa only [h,mul_smul,inv_smul_smul] using e
  change (P.coordinates (g⁻¹ • R.slice (F w))).2 = P.label (g⁻¹ • R.slice (F w)).val at hl
  change P.label (act g⁻¹ (R.slice (F w)).val) = w
  rw [← acts, ← hl, shifted]
  exact congrArg Prod.snd hr

include acts hol same in
/-- At two slice representatives of the same orbit, the lifts given by
mutually inverse transporters are inverse holomorphic germs and agree
with the quotient projection. This works at nontrivial stabilizers. -/
theorem HolomorphicSliceAt.biholomorphic_transition :
    F u = v ∧ R.transition P act g⁻¹ v = u ∧
    ContDiffAt ℂ n F u ∧ ContDiffAt ℂ n (R.transition P act g⁻¹) v ∧
    (R.transition P act g⁻¹ ∘ F =ᶠ[𝓝 u] id) ∧
    (F ∘ R.transition P act g⁻¹ =ᶠ[𝓝 v] id) ∧
    ∀ᶠ w in 𝓝 u, orbitMk (G := Q) (R.slice (F w)) = orbitMk (P.slice w) := by
  have ginv : g⁻¹ • R.slice v = P.slice u := by rw [← same,inv_smul_smul]
  obtain ⟨point,smooth,relation,_⟩ := transition_data P R act acts hol g same
  obtain ⟨back,backSmooth,_,_⟩ := transition_data R P act acts hol g⁻¹ ginv
  refine ⟨point,back,smooth,backSmooth,transition_leftInverse P R act acts hol g same,?_,?_⟩
  · simpa only [inv_inv] using transition_leftInverse R P act acts hol g⁻¹ ginv
  · filter_upwards [relation] with w hw
    exact (orbitMk_eq_of_smul hw).symm.trans (orbitMk_eq_of_smul (rfl : g • P.slice w = _))

include acts hol same in
/-- If the stabilizer actions on the two slices are related by the
transporter, the overlap lift intertwines them near the chosen point. -/
theorem HolomorphicSliceAt.transition_equivariant
    (a b : Q) (commutes : b * g = g * a)
    (α : U → U) (β : V → V) (hα : α u = u) (hβ : β v = v)
    (cα : ContinuousAt α u) (cβ : ContinuousAt β v)
    (eα : ∀ᶠ w in 𝓝 u, P.slice (α w) = a • P.slice w)
    (eβ : ∀ᶠ z in 𝓝 v, R.slice (β z) = b • R.slice z) :
    F ∘ α =ᶠ[𝓝 u] β ∘ F := by
  obtain ⟨center,smooth,relation,hgauge⟩ := transition_data P R act acts hol g same
  have nearF : Tendsto F (𝓝 u) (𝓝 v) := by
    simpa only [center] using smooth.continuousAt.tendsto
  have nearβ : Tendsto (β ∘ F) (𝓝 u) (𝓝 v) := by
    simpa only [hβ] using cβ.tendsto.comp nearF
  let k : U → Q := fun w => b * gauge w * b⁻¹
  have nearK : Tendsto k (𝓝 u) (𝓝 (1 : Q)) := by
    simpa only [mul_one,mul_inv_cancel] using
      (((tendsto_const_nhds (x := b)).mul hgauge).mul (tendsto_const_nhds (x := b⁻¹)))
  have nearRight : Tendsto (fun w => (k w, β (F w))) (𝓝 u) (𝓝 ((1 : Q),v)) :=
    nearK.prodMk_nhds nearβ
  have nearα : Tendsto α (𝓝 u) (𝓝 u) := by simpa only [hα] using cα.tendsto
  have nearMoved := (move_tendsto P R g same).comp nearα
  filter_upwards [eα,nearF.eventually eβ,relation,nearRight.eventually R.right,
    nearMoved.eventually R.label_eq] with w hw hβw hrel hright hlabel
  have e : g • P.slice (α w) = k w • R.slice (β (F w)) := calc
    _ = (g * a) • P.slice w := by rw [hw,mul_smul]
    _ = b • (g • P.slice w) := by rw [← commutes,mul_smul]
    _ = b • (gauge w • R.slice (F w)) := by rw [hrel]
    _ = _ := by rw [hβw]; simp only [k,mul_smul,inv_smul_smul]
  change (R.coordinates (g • P.slice (α w))).2 = R.label (g • P.slice (α w)).val at hlabel
  change R.label (act g (P.slice (α w)).val) = β (F w)
  rw [← acts, ← hlabel, e]
  exact congrArg Prod.snd hright

end Overlap

section FiniteChart

variable [TopologicalSpace Q]
local notation "Orbit" => MulAction.orbitRel.Quotient Q (Subtype solution)

/-- A finite quotient chart together with the holomorphic local
products furnishing its overlap lifts. -/
structure FiniteHolomorphicOrbitChart (n : WithTop ℕ∞) (Q : Type*) [Group Q] [TopologicalSpace Q]
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    (solution : M → Prop) [MulAction Q (Subtype solution)]
    (x : Subtype solution) (U : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [MulAction (MulAction.stabilizer Q x) U] where
  finite_stabilizer : Finite (MulAction.stabilizer Q x)
  source : Set U
  target : Set (MulAction.orbitRel.Quotient Q (Subtype solution))
  open_source : IsOpen source
  open_target : IsOpen target
  stable : ∀ (h : MulAction.stabilizer Q x) {u : U}, u ∈ source → h • u ∈ source
  orbitChart : letI := invariantSliceAction source stable
    MulAction.orbitRel.Quotient (MulAction.stabilizer Q x) source ≃ₜ target
  slice : U → Subtype solution
  slice_equivariant (h : MulAction.stabilizer Q x) (u : U) : u ∈ source →
    slice (h • u) = (h : Q) • slice u
  slice_stabilizer (u : U) : u ∈ source → ∀ g : Q, g • slice u = slice u →
    ∃ h : MulAction.stabilizer Q x, (h : Q) = g ∧ h • u = u
  represents (u : source) : letI := invariantSliceAction source stable
    (orbitChart (orbitMk (G := MulAction.stabilizer Q x) u) :
      MulAction.orbitRel.Quotient Q (Subtype solution)) = orbitMk (G := Q) (slice u)
  action_holomorphic (h : MulAction.stabilizer Q x) (u : U) : u ∈ source →
    ContDiffAt ℂ n (fun w : U => h • w) u
  germAt (u : U) : u ∈ source → HolomorphicSliceAt (E := E) n Q solution u
  germ_slice (u : U) (hu : u ∈ source) : (germAt u hu).slice = slice

variable {n : WithTop ℕ∞} {x : Subtype solution} [MulAction (MulAction.stabilizer Q x) U]

/-- The projection of an open slice into the orbit quotient. -/
def FiniteHolomorphicOrbitChart.projection (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (u : C.source) : Orbit :=
  letI := invariantSliceAction C.source C.stable
  C.orbitChart (orbitMk (G := MulAction.stabilizer Q x) u)

theorem FiniteHolomorphicOrbitChart.projection_eq
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U) (u : C.source) :
    C.projection u = orbitMk (G := Q) (C.slice u) :=
  C.represents u

private theorem FiniteHolomorphicOrbitChart.stabilizer_eq_map
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U) (u : C.source) :
    MulAction.stabilizer Q (C.slice u) =
      (MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)).map
        (MulAction.stabilizer Q x).subtype := by
  ext g
  rw [MulAction.mem_stabilizer_iff,Subgroup.mem_map]
  constructor
  · intro hg
    obtain ⟨h,hh,fixes⟩ := C.slice_stabilizer u u.property g hg
    exact ⟨h, MulAction.mem_stabilizer_iff.mpr fixes, hh⟩
  · rintro ⟨h,hh,rfl⟩
    change (h : Q) • C.slice u = C.slice u
    rw [← C.slice_equivariant h u u.property,MulAction.mem_stabilizer_iff.mp hh]

/-- The stabilizer in a finite slice chart is the actual gauge
stabilizer of its chosen representative, by inclusion in the gauge group. -/
def FiniteHolomorphicOrbitChart.stabilizerEquiv
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U) (u : C.source) :
    MulAction.stabilizer (MulAction.stabilizer Q x) (u : U) ≃*
      MulAction.stabilizer Q (C.slice u) :=
  ((MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)).equivMapOfInjective
    (MulAction.stabilizer Q x).subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr (C.stabilizer_eq_map u).symm)

@[simp] theorem FiniteHolomorphicOrbitChart.stabilizerEquiv_val
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U) (u : C.source)
    (h : MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)) :
    (C.stabilizerEquiv u h).val = h.val.val := rfl

/-- Conjugation by a specified transporter, with the two stabilizers
at the specified representatives. -/
def transporterStabilizerEquiv {a b : Subtype solution} (g : Q) (hg : g • a = b) :
    MulAction.stabilizer Q a ≃* MulAction.stabilizer Q b :=
  ((MulAut.conj g).subgroupMap (MulAction.stabilizer Q a)).trans
    (MulEquiv.subgroupCongr (by rw [← hg,MulAction.stabilizer_smul_eq_stabilizer_map_conj]; rfl))

omit [TopologicalSpace M] [TopologicalSpace Q] in
@[simp] theorem transporterStabilizerEquiv_val {a b : Subtype solution}
    (g : Q) (hg : g • a = b) (h : MulAction.stabilizer Q a) :
    (transporterStabilizerEquiv g hg h).val = g * h.val * g⁻¹ := rfl

variable [IsTopologicalGroup Q] [ContinuousConstSMul Q (Subtype solution)]
  {y : Subtype solution} [MulAction (MulAction.stabilizer Q y) V]

/-- For any chosen lifts of an overlap point in the two finite charts,
there are mutually inverse holomorphic transition germs covering the
identity of the orbit quotient. -/
theorem FiniteHolomorphicOrbitChart.overlap_equivariant
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V)
    (act : Q → M → M)
    (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
    (hol : ∀ g a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) a)
    (u : C.source) (v : D.source) (same : C.projection u = D.projection v) :
    ∃ τ : MulAction.stabilizer (MulAction.stabilizer Q x) (u : U) ≃*
        MulAction.stabilizer (MulAction.stabilizer Q y) (v : V),
      ∃ f : U → V, ∃ back : V → U,
      f u = (v : V) ∧ back v = (u : U) ∧
      ContDiffAt ℂ n f (u : U) ∧ ContDiffAt ℂ n back (v : V) ∧
      (back ∘ f =ᶠ[𝓝 (u : U)] id) ∧ (f ∘ back =ᶠ[𝓝 (v : V)] id) ∧
      (∀ᶠ w in 𝓝 (u : U), ∃ hw : w ∈ C.source, ∃ hz : f w ∈ D.source,
        C.projection ⟨w,hw⟩ = D.projection ⟨f w,hz⟩) ∧
      ∀ᶠ w in 𝓝 (u : U), ∀ h, f (h.val • w) = (τ h).val • f w := by
  let P := C.germAt u u.property
  let R := D.germAt v v.property
  have slicep : P.slice = C.slice := C.germ_slice _ _
  have slicer : R.slice = D.slice := D.germ_slice _ _
  have eq : orbitMk (G := Q) (R.slice v) = orbitMk (P.slice u) := by
    rw [slicep,slicer,← C.projection_eq u,← D.projection_eq v]
    exact same.symm
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact' eq))
  have transport : g • C.slice u = D.slice v := by simpa only [slicep,slicer] using hg
  let τ := ((C.stabilizerEquiv u).trans (transporterStabilizerEquiv g transport)).trans
    (D.stabilizerEquiv v).symm
  obtain ⟨hf,hb,hhol,hback,left,right,project⟩ :=
    P.biholomorphic_transition R act acts hol g hg
  refine ⟨τ,P.transition R act g,R.transition P act g⁻¹,hf,hb,hhol,hback,left,right,?_,?_⟩
  have nearF : Tendsto (P.transition R act g) (𝓝 (u : U)) (𝓝 (v : V)) := by
    simpa only [hf] using hhol.continuousAt.tendsto
  · filter_upwards [C.open_source.mem_nhds u.property, nearF.eventually (D.open_source.mem_nhds v.property),
      project] with w hw hz hp
    refine ⟨hw,hz,?_⟩
    rw [C.projection_eq,D.projection_eq]
    simpa only [slicep,slicer] using hp.symm
  · letI := C.finite_stabilizer
    letI : Finite (MulAction.stabilizer (MulAction.stabilizer Q x) (u : U)) :=
      Finite.of_injective Subtype.val Subtype.val_injective
    apply Filter.eventually_all.mpr
    intro h
    let k := (τ h).val
    have kcoe : k.val = g * h.val.val * g⁻¹ := by
      have he := congrArg Subtype.val ((D.stabilizerEquiv v).apply_symm_apply
        (transporterStabilizerEquiv g transport (C.stabilizerEquiv u h)))
      simpa only [k,τ,MulEquiv.trans_apply,stabilizerEquiv_val,transporterStabilizerEquiv_val] using he
    have comm : k.val * g = g * h.val.val := by rw [kcoe]; simp [mul_assoc]
    have fixU : h.val • (u : U) = u := MulAction.mem_stabilizer_iff.mp h.property
    have fixV : k • (v : V) = v := MulAction.mem_stabilizer_iff.mp (τ h).property
    have eU : ∀ᶠ w in 𝓝 (u : U), P.slice (h.val • w) = h.val.val • P.slice w := by
      filter_upwards [C.open_source.mem_nhds u.property] with w hw
      simpa only [slicep] using C.slice_equivariant h.val w hw
    have eV : ∀ᶠ w in 𝓝 (v : V), R.slice (k • w) = k.val • R.slice w := by
      filter_upwards [D.open_source.mem_nhds v.property] with w hw
      simpa only [slicer] using D.slice_equivariant k w hw
    exact P.transition_equivariant R act acts hol g hg h.val.val k.val comm
      _ _ fixU fixV (C.action_holomorphic h.val u u.property).continuousAt
      (D.action_holomorphic k v v.property).continuousAt eU eV

/-- The underlying biholomorphic overlap of finite charts. -/
theorem FiniteHolomorphicOrbitChart.overlap
    (C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U)
    (D : FiniteHolomorphicOrbitChart (E := E) n Q solution y V)
    (act : Q → M → M)
    (acts : ∀ g (z : Subtype solution), (g • z : Subtype solution).val = act g z)
    (hol : ∀ g a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) n (act g) a)
    (u : C.source) (v : D.source) (same : C.projection u = D.projection v) :
    ∃ f : U → V, ∃ back : V → U,
      f u = (v : V) ∧ back v = (u : U) ∧
      ContDiffAt ℂ n f (u : U) ∧ ContDiffAt ℂ n back (v : V) ∧
      (back ∘ f =ᶠ[𝓝 (u : U)] id) ∧ (f ∘ back =ᶠ[𝓝 (v : V)] id) ∧
      ∀ᶠ w in 𝓝 (u : U), ∃ hw : w ∈ C.source, ∃ hz : f w ∈ D.source,
        C.projection ⟨w,hw⟩ = D.projection ⟨f w,hz⟩ := by
  obtain ⟨_,f,back,hf,hb,holF,holB,left,right,rep,_⟩ := C.overlap_equivariant D act acts hol u v same
  exact ⟨f,back,hf,hb,holF,holB,left,right,rep⟩

end FiniteChart

section Construction

variable [TopologicalSpace Q] [ContinuousMul Q] [ProperSMul Q (Subtype solution)]
  {n : WithTop ℕ∞} (x : Subtype solution)
  [Finite (MulAction.stabilizer Q x)] [MulAction (MulAction.stabilizer Q x) U]
  [ContinuousConstSMul (MulAction.stabilizer Q x) U]

/-- The finite-stabilizer quotient obtained from a local solution
product supplies the holomorphic overlap germs at every slice point. -/
theorem exists_finiteHolomorphicOrbitChart
    (fixes : ∀ h : MulAction.stabilizer Q x, h • (0 : U) = 0)
    (slice : U → Subtype solution) (coords : Subtype solution → Q × U)
    (label : M → U) (at_origin : slice 0 = x)
    (equivariant : ∀ h : MulAction.stabilizer Q x,
      ∀ᶠ u in 𝓝 (0 : U), slice (h • u) = (h : Q) • slice u)
    (slice_holomorphic : ∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (Subtype.val ∘ slice) u)
    (label_holomorphic : ∀ᶠ z in 𝓝 x.val, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n label z)
    (label_eq : ∀ z, (coords z).2 = label (z : M))
    (action_holomorphic : ∀ (h : MulAction.stabilizer Q x) u, ContDiffAt ℂ n (fun w : U => h • w) u)
    (coords_cont : ∀ᶠ z in 𝓝 x, ContinuousAt coords z)
    (left : ∀ᶠ z in 𝓝 x, (coords z).1 • slice (coords z).2 = z)
    (right : ∀ᶠ p : Q × U in 𝓝 ((1 : Q),(0 : U)), coords (p.1 • slice p.2) = p) :
    ∃ C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U,
      0 ∈ C.source ∧ orbitMk (G := Q) x ∈ C.target := by
  have nearSlice : Tendsto (Subtype.val ∘ slice) (𝓝 (0 : U)) (𝓝 x.val) := by
    have h := slice_holomorphic.self_of_nhds.continuousAt.tendsto
    simpa only [Function.comp_apply,at_origin] using h
  have good := slice_holomorphic.and (nearSlice.eventually label_holomorphic)
  obtain ⟨W,hW,openW,zeroW⟩ := eventually_nhds_iff.mp good
  have slice_cont : ∀ᶠ u in 𝓝 (0 : U), ContinuousAt slice u :=
    slice_holomorphic.mono fun _ hu => tendsto_subtype_rng.2 hu.continuousAt
  obtain ⟨S,A,hS,h0,sub,hA,center,stable,e,rep,sliceEquiv,stabilizers,germs⟩ :=
    exists_finite_stabilizer_orbit_chart_with_germs x 0 fixes openW zeroW
      slice coords at_origin equivariant slice_cont coords_cont left right
  refine ⟨{
    finite_stabilizer := inferInstance
    source := S
    target := A
    open_source := hS
    open_target := hA
    stable := stable
    orbitChart := e
    slice := slice
    slice_equivariant := sliceEquiv
    slice_stabilizer := stabilizers
    represents := rep
    action_holomorphic := fun h u _ => action_holomorphic h u
    germAt := fun u hu => {
      slice := slice
      coordinates := coords
      label := label
      slice_holomorphic := (hW u (sub hu)).1
      label_holomorphic := (hW u (sub hu)).2
      label_eq := Eventually.of_forall label_eq
      continuous_coordinates := (germs u hu).1
      left := (germs u hu).2.1
      right := (germs u hu).2.2 }
    germ_slice := fun _ _ => rfl },h0,center⟩

variable {G : Type*} [TopologicalSpace G] [Zero G]

/-- Translate the gauge parameter to the actual group and retain the
holomorphic local products of the resulting finite quotient chart. -/
theorem SolutionProductGerm.exists_finiteHolomorphicOrbitChart
    {act₀ : G × M → M} (P : SolutionProductGerm (U := U) act₀ solution x.val)
    (groupChart : OpenPartialHomeomorph Q G) (one_mem : (1 : Q) ∈ groupChart.source)
    (chart_one : groupChart 1 = 0)
    (identity : ∀ z, act₀ (0,z) = z)
    (compatible : ∀ a ∈ groupChart.target, ∀ z : Subtype solution,
      (groupChart.symm a • z : Subtype solution).val = act₀ (a,(z : M)))
    (fixes : ∀ h : MulAction.stabilizer Q x, h • (0 : U) = 0)
    (equivariant : ∀ h : MulAction.stabilizer Q x, ∀ᶠ u in 𝓝 (0 : U),
      ∀ hu : solution (P.sectionMap u), P.sectionMap (h • u) =
        ((h : Q) • (⟨P.sectionMap u,hu⟩ : Subtype solution) : Subtype solution).val)
    (section_holomorphic : ∀ᶠ u in 𝓝 (0 : U),
      ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n P.sectionMap u)
    (label_holomorphic : ∀ᶠ z in 𝓝 x.val,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,U) n (fun z => (P.coordinates z).2) z)
    (action_holomorphic : ∀ (h : MulAction.stabilizer Q x) u, ContDiffAt ℂ n (fun w : U => h • w) u) :
    ∃ C : FiniteHolomorphicOrbitChart (E := E) n Q solution x U,
      0 ∈ C.source ∧ orbitMk (G := Q) x ∈ C.target := by
  obtain ⟨W,slice,coords,openW,zeroW,solved,value,slice_at,labels,_,cc,left,right⟩ :=
    P.exists_group_coordinate_germ x.property groupChart one_mem chart_one identity compatible
  have nearW : ∀ᶠ u in 𝓝 (0 : U), u ∈ W := openW.mem_nhds zeroW
  have slide (h : MulAction.stabilizer Q x) :
      ∀ᶠ u in 𝓝 (0 : U), slice (h • u) = (h : Q) • slice u := by
    have near : Tendsto (fun u : U => h • u) (𝓝 0) (𝓝 0) := by
      simpa only [ContinuousAt,fixes h] using (continuous_const_smul h).continuousAt (x := (0 : U))
    filter_upwards [equivariant h,nearW,near.eventually nearW] with u he hu hv
    apply Subtype.ext
    have point : slice u = ⟨P.sectionMap u,solved u hu⟩ := Subtype.ext (value u hu)
    rw [point,value (h • u) hv]
    exact he (solved u hu)
  have holSlice : ∀ᶠ u in 𝓝 (0 : U), ContMDiffAt 𝓘(ℂ,U) 𝓘(ℂ,E) n (Subtype.val ∘ slice) u := by
    filter_upwards [section_holomorphic,nearW] with u he hu
    apply he.congr_of_eventuallyEq
    have h : ∀ᶠ w in 𝓝 u, w ∈ W := openW.mem_nhds hu
    exact h.mono fun w hw => value w hw
  exact NonlinearHodge.PaperGeometry.HitchinSlice.exists_finiteHolomorphicOrbitChart x fixes
    slice coords (fun z => (P.coordinates z).2) slice_at slide holSlice label_holomorphic
    labels action_holomorphic cc left right

end Construction

end NonlinearHodge.PaperGeometry.HitchinSlice
