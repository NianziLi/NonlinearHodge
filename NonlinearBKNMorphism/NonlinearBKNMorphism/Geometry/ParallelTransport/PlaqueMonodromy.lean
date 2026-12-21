import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueTopology

/-! # Homotopy invariance for horizontal lifts in pointwise flat charts -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology unitInterval

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)

include P in
theorem continuous_projection : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (continuous_fst.continuousAt.comp ((P.chart x).continuousAt (P.center x))).congr ?_
  filter_upwards [(P.chart x).open_source.mem_nhds (P.center x)] with t ht
  exact P.projects x t ht

theorem plaque_to_original_continuous :
    @Continuous (PlaquePoint X) X.carrier P.plaqueTopology X.topology PlaquePoint.val :=
  continuous_def.mpr fun _ => P.ordinary_open_isPlaqueOpen

theorem continuous_of_horizontal {T : Type*} [TopologicalSpace T] {c : T → X.carrier}
    (hc : Continuous c) (h : P.Horizontal c) :
    @Continuous T (PlaquePoint X) _ P.plaqueTopology (fun t => ⟨c t⟩) := by
  letI := P.plaqueTopology
  apply continuous_def.mpr
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro t ht
  let e := P.chart (c t)
  have src : c t ∈ e.source := P.center _
  have nf := (P.continuous_projection.comp hc).continuousAt (hU _ ht _ src)
  have nc := hc.continuousAt (e.open_source.mem_nhds src)
  filter_upwards [nf, nc, h (c t) t src] with r hr hsrc hl
  have he : e (c r) = (f (c r),(e (c t)).2) := Prod.ext (P.projects _ _ hsrc) hl
  change (⟨c r⟩ : PlaquePoint X) ∈ U
  change (⟨e.symm (f (c r),(e (c t)).2)⟩ : PlaquePoint X) ∈ U at hr
  rwa [← he, e.left_inv hsrc] at hr

/-- Conversely, a continuous path for the horizontal topology has locally
constant labels in the original product charts. -/
theorem horizontal_of_continuous (compat : P.Compatible)
    {T : Type*} [TopologicalSpace T] {c : T → X.carrier}
    (hc : @Continuous T (PlaquePoint X) _ P.plaqueTopology (fun t => ⟨c t⟩)) :
    P.Horizontal c := by
  letI := P.plaqueTopology
  intro i t ht
  let e := P.chart i
  let U : Set B.carrier := (fun b : B.carrier => (b,(e (c t)).2)) ⁻¹' e.target
  have ho : IsOpen U := e.open_target.preimage (continuous_id.prodMk continuous_const)
  let d (b : B.carrier) : PlaquePoint X := ⟨P.decode i (c t) b⟩
  have po : IsOpen (d '' U) := P.plaque_isOpen (i := i) (x := c t) compat ho (fun _ h => h)
  have p0 : (⟨c t⟩ : PlaquePoint X) ∈ d '' U :=
    ⟨f (c t), mem_of_mem_nhds (show U ∈ 𝓝 (f (c t)) from P.decode_target ht),
      congrArg PlaquePoint.mk (P.decode_self ht)⟩
  have hn := hc.continuousAt (po.mem_nhds p0)
  filter_upwards [hn] with s hs
  obtain ⟨b,hb,hbs⟩ := hs
  have hv := congrArg PlaquePoint.val hbs
  change P.decode i (c t) b = c s at hv
  rw [← hv]
  have eq := congrArg Prod.snd (e.right_inv (show (b,(e (c t)).2) ∈ e.target from hb))
  exact eq

private theorem plaque_t2 : @T2Space (PlaquePoint X) P.plaqueTopology := by
  letI := P.plaqueTopology
  constructor
  intro a b ne
  have hn : a.val ≠ b.val := fun he => ne (by cases a; cases b; cases he; rfl)
  obtain ⟨U,V,hU,hV,aU,bV,disj⟩ := t2_separation hn
  exact ⟨PlaquePoint.val ⁻¹' U,PlaquePoint.val ⁻¹' V,P.ordinary_open_isPlaqueOpen hU,
    P.ordinary_open_isPlaqueOpen hV,aU,bV,disj.preimage _⟩

theorem horizontal_eq_of_same_start (compat : P.Compatible)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {c d : T → X.carrier} (hc : Continuous c) (hd : Continuous d)
    (pc : P.Horizontal c) (pd : P.Horizontal d)
    (over : f ∘ c = f ∘ d) (t : T) (init : c t = d t) : c = d := by
  letI := P.plaqueTopology
  letI := P.plaque_t2
  have sep := T2Space.isSeparatedMap (f ∘ PlaquePoint.val : PlaquePoint X → B.carrier)
  have eq := sep.eq_of_comp_eq (P.plaque_localHomeomorph compat).isLocallyInjective
    (P.continuous_of_horizontal hc pc) (P.continuous_of_horizontal hd pd) over t
    (congrArg PlaquePoint.mk init)
  exact funext fun s => congrArg PlaquePoint.val (congr_fun eq s)

/-- A homotopy of paths with fixed endpoints preserves horizontal
transport whenever each member of the homotopy admits a horizontal
lift from the specified initial point. Lifts need only be continuous
individually in the original manifold topology. -/
theorem horizontal_monodromy (compat : P.Compatible)
    {γ₀ γ₁ : C(I,B.carrier)} (H : γ₀.HomotopyRel γ₁ {0,1})
    (L : I → C(I,X.carrier)) (hL : ∀ t, P.Horizontal (L t))
    (over : ∀ t s, f (L t s) = H (t,s)) (start : ∀ t, L t 0 = L 0 0) (t : I) :
    L t 1 = L 0 1 := by
  letI := P.plaqueTopology
  letI := P.plaque_t2
  let lifts (r : I) : C(I,PlaquePoint X) :=
    ⟨fun s => ⟨L r s⟩, P.continuous_of_horizontal (L r).continuous (hL r)⟩
  exact congrArg PlaquePoint.val
    ((P.plaque_localHomeomorph compat).monodromy_theorem
      (T2Space.isSeparatedMap (f ∘ PlaquePoint.val)) H lifts over
      (fun r => congrArg PlaquePoint.mk (start r)) t)

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
