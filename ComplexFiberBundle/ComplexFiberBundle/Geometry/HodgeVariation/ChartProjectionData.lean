import ComplexFiberBundle.Geometry.HodgeVariation.ChartLevelLift

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

def ProjectionAt (p : X → U) (M : ComplexBase U) (A : GeometricChart r)
    (x : A.D.Pts) (P : Coord A.D.dim → Coord (M.dim (p (A.c x)))) : Prop :=
  AnalyticAt ℂ P x.val ∧ Function.Surjective (fderiv ℂ P x.val) ∧
    ∀ᶠ z in 𝓝 x.val, ∃ v : A.D.Pts, v.val = z ∧
      p (A.c v) ∈ (M.c (p (A.c x))).source ∧ P z = M.c (p (A.c x)) (p (A.c v))

variable {A : GeometricChart r} {C : GeometricChart s} {x : A.D.Pts} {y : C.D.Pts}
    {P : Coord A.D.dim → Coord (M.dim (p (A.c x)))}
    {Q : Coord C.D.dim → Coord (N.dim (q (C.c y)))}

abbrev coord (A : GeometricChart r) (x : A.D.Pts) (z : Coord A.D.dim) : X :=
  A.c (ret x z)

theorem coord_self : coord A x x.val = A.c x := by rw [coord,ret_val]

theorem ProjectionAt.center (hp : ProjectionAt p M A x P) :
    P x.val = (M.c (p (A.c x))) (p (A.c x)) := by
  obtain ⟨v,hv,_,he⟩ := hp.2.2.self_of_nhds
  rwa [show v = x from Subtype.ext hv] at he

theorem ProjectionAt.near (hp : ProjectionAt p M A x P) :
    ∀ᶠ z in 𝓝 x.val, z ∈ A.D.region ∧ p (coord A x z) ∈ (M.c (p (A.c x))).source ∧
      P z = M.c (p (A.c x)) (p (coord A x z)) := by
  filter_upwards [hp.2.2] with z hz
  obtain ⟨v,rfl,hv,he⟩ := hz
  rw [coord,ret_val]
  exact ⟨v.property,hv,he⟩

theorem ProjectionAt.level (hp : ProjectionAt p M A x P) :
    ∀ᶠ z in 𝓝 x.val, P z = P x.val ↔ p (coord A x z) = p (A.c x) := by
  filter_upwards [hp.near] with z hz
  rw [hz.2.2,hp.center]
  exact ⟨(M.c _).injOn hz.2.1 (M.mem _),fun e => congrArg _ e⟩

theorem coord_unique {z z' : Coord A.D.dim} (hz : z ∈ A.D.region) (hz' : z' ∈ A.D.region)
    (he : coord A x z = coord A x z') : z = z' :=
  (val_ret x hz).symm.trans ((congrArg Subtype.val (A.inj he)).trans (val_ret x hz'))

theorem param_pair {T : Parameter} {n k : ℕ} {w : T.Pts → Coord n × Coord k}
    (hw : ∀ t, ParamAt T w t) :
    (∀ t, ParamAt T (fun a => (w a).1) t) ∧ (∀ t, ParamAt T (fun a => (w a).2) t) := by
  constructor
  · intro t
    obtain ⟨f,hf,ef⟩ := hw t
    exact ⟨fun z => (f z).1,hf.mono fun _ h => h.fst,ef.mono fun _ e => congrArg Prod.fst e⟩
  · intro t
    obtain ⟨f,hf,ef⟩ := hw t
    exact ⟨fun z => (f z).2,hf.mono fun _ h => h.snd,ef.mono fun _ e => congrArg Prod.snd e⟩

theorem param_base {T : Parameter} (u : U) {w : T.Pts → Coord (M.dim u)}
    (hw : ∀ t, ParamAt T w t) (hm : ∀ t, w t ∈ (M.c u).target) :
    M.plots T ((M.c u).symm ∘ w) := by
  have hc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨f,hf,ef⟩ := hw t
    exact (hf.self_of_nhds.continuousAt.comp
      (continuous_subtype_val.continuousAt (x := t))).congr ef
  refine ⟨(M.c u).symm.continuousOn.comp_continuous hc hm,?_⟩
  intro t i hi
  obtain ⟨f,hf,ef⟩ := hw t
  have ho := (M.c u).symm.isOpen_inter_preimage (M.c i).open_source
  have hv : f t.val ∈ (M.c u).target ∩ (M.c u).symm ⁻¹' (M.c i).source := by
    rw [ef.self_of_nhds]
    exact ⟨hm t,hi⟩
  refine ⟨(M.c i) ∘ (M.c u).symm ∘ f,?_,ef.mono fun _ e => congrArg _ (congrArg _ e)⟩
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually (ho.eventually_mem hv)]
    with z hz h
  exact (M.change u i _ h.1 h.2).comp z hz

abbrev Twist (M : ComplexBase U) (N : ComplexBase B) (φ : U → B) (u : U) (b : B) :=
  (N.c b) ∘ φ ∘ (M.c u).symm

theorem twist_data (hp : ProjectionAt p M A x P) (hq : ProjectionAt q N C y Q)
    (hφ : ComplexBase.Hol M N φ) (h : q (C.c y) = φ (p (A.c x))) :
    let e := M.c (p (A.c x))
    let d := N.c (q (C.c y))
    let f := Twist M N φ (p (A.c x)) (q (C.c y))
    AnalyticAt ℂ f (P x.val) ∧ Q y.val = f (P x.val) ∧
    e.symm (P x.val) = p (A.c x) ∧
    ∀ᶠ z in 𝓝 (P x.val), z ∈ e.target ∧ φ (e.symm z) ∈ d.source := by
  intro e d f
  have hn : e.symm (P x.val) = p (A.c x) := by
    rw [hp.center]
    exact e.left_inv (M.mem _)
  have ho := e.symm.isOpen_inter_preimage (d.open_source.preimage hφ.1)
  have hv : P x.val ∈ e.target ∩ e.symm ⁻¹' (φ ⁻¹' d.source) :=
    ⟨by rw [hp.center]; exact e.map_source (M.mem _),by
      change φ (e.symm _) ∈ d.source
      rw [hn,← h]
      exact N.mem _⟩
  refine ⟨differentiableOn_analyticOnNhd ho
    (fun z hz => (hφ.2 _ _ _ hz.1 hz.2).differentiableWithinAt) _ hv,?_,hn,ho.eventually_mem hv⟩
  change Q y.val = d (φ (e.symm (P x.val)))
  rw [hq.center,hn,← h]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
