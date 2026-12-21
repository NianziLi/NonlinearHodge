import NonlinearBKNMorphism.Geometry.FlatBundles.FlatDifferentialAtlas

/-! # Continuation of local horizontal plaques

Completeness supplies the individual lifts. Finite subdivision of a
reference lift gives the germ of the endpoint as a finite composite of
holomorphic chart maps, even for a noncompact fiber. -/

noncomputable section

open Set Filter Topology
open scoped Manifold unitInterval Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts

universe u

/-- Pointwise product charts, with the projection given by the first coordinate.
The target may be any open subset of a product. -/
structure PlaqueAtlas (X B Z : ComplexManifold.{u}) (f : X.carrier → B.carrier) where
  chart : X.carrier → OpenPartialHomeomorph X.carrier (B.carrier × Z.carrier)
  center : ∀ x, x ∈ (chart x).source
  projects : ∀ i x, x ∈ (chart i).source → (chart i x).1 = f x
  forward : ∀ i x, x ∈ (chart i).source →
    MDifferentiableAt 𝓘(ℂ,X.model) (𝓘(ℂ,B.model).prod 𝓘(ℂ,Z.model)) (chart i) x
  inverse : ∀ i p, p ∈ (chart i).target →
    MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Z.model)) 𝓘(ℂ,X.model) (chart i).symm p

namespace PlaqueAtlas
variable {X B Z A : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)


private theorem preconnected_segment (s t : I) : IsPreconnected (Icc s t) := by
  have he : Set.projIcc (0 : ℝ) 1 zero_le_one '' Icc (s : ℝ) (t : ℝ) = Icc s t := by
    ext r
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hq' : q ∈ unitInterval := ⟨s.property.1.trans hq.1,hq.2.trans t.property.2⟩
      rw [Set.projIcc_of_mem zero_le_one hq']
      exact hq
    · intro hr
      exact ⟨r.val,hr,Set.projIcc_of_mem zero_le_one r.property⟩
  rw [← he]
  exact isPreconnected_Icc.image _ continuous_projIcc.continuousOn

/-- A continuous curve is horizontal when its vertical label in every
plaque chart is locally constant on the part of the curve in that chart. -/
def Horizontal {T : Type*} [TopologicalSpace T] (c : T → X.carrier) : Prop :=
  ∀ i (t : T), c t ∈ (P.chart i).source →
    (fun s => (P.chart i (c s)).2) =ᶠ[𝓝 t] fun _ => (P.chart i (c t)).2

theorem Horizontal.comp {T W : Type*} [TopologicalSpace T] [TopologicalSpace W]
    {c : T → X.carrier} (h : P.Horizontal c) {g : W → T} (g_cont : Continuous g) :
    P.Horizontal (c ∘ g) :=
  fun i t ht => g_cont.continuousAt.eventually (h i (g t) ht)

/-- If the whole proposed lifted segment lies in a chart, it agrees with
any horizontal lift starting at the same point. -/
theorem eq_decode_on_interval {s t : I} (hst : s ≤ t)
    (i : X.carrier) (c : C(I,X.carrier)) (horizontal : P.Horizontal c)
    (g : C(I,B.carrier)) (projects : ∀ r, f (c r) = g r)
    (init : c s ∈ (P.chart i).source)
    (target : ∀ r ∈ Icc s t, (g r,(P.chart i (c s)).2) ∈ (P.chart i).target) :
    c t = (P.chart i).symm (g t,(P.chart i (c s)).2) := by
  let e := P.chart i
  let z := (e (c s)).2
  let d : Icc s t → X.carrier := fun r => e.symm (g r.1,z)
  have hd : Continuous d := e.continuousOn_invFun.comp_continuous
    ((g.continuous.comp continuous_subtype_val).prodMk continuous_const) (fun r => target _ r.2)
  let good : Set (Icc s t) := {r | c r.1 = d r}
  have cl : IsClosed good := isClosed_eq (c.continuous.comp continuous_subtype_val) hd
  have op : IsOpen good := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have eq : c r.1 = d r := hr
    have src : c r.1 ∈ e.source := eq ▸ e.map_target (target _ r.2)
    have lab : (e (c r.1)).2 = z := by
      rw [eq]
      have h : e (d r) = (g r.1,z) := e.right_inv (target _ r.2)
      have h' := congrArg Prod.snd h
      exact h'
    have ns := c.continuous.continuousAt (e.open_source.mem_nhds src)
    have nl := horizontal i r.1 src
    have n := continuous_subtype_val.continuousAt (x := r)
    filter_upwards [n.eventually ns, n.eventually nl] with q hq hlabel
    change c q.1 = d q
    have he : e (c q.1) = (g q.1,z) :=
      Prod.ext ((P.projects i _ hq).trans (projects _)) (hlabel.trans lab)
    change c q.1 = e.symm (g q.1,z)
    rw [← he, e.left_inv hq]
  have hstart : (⟨s,le_rfl,hst⟩ : Icc s t) ∈ good := by
    change c s = e.symm (g s,z)
    rw [← projects s, ← P.projects i _ init]
    exact (e.left_inv init).symm
  letI : PreconnectedSpace (Icc s t) := isPreconnected_iff_preconnectedSpace.mp (preconnected_segment _ _)
  have all : good = univ := (show IsClopen good from ⟨cl,op⟩).eq_univ ⟨_,hstart⟩
  have ht : (⟨t,hst,le_rfl⟩ : Icc s t) ∈ good := all ▸ trivial
  exact ht

/-- Every family of existing horizontal lifts has holomorphic endpoints
when its initial values and its fixed-time base maps are holomorphic.
No regular dependence of the lifts on parameters is assumed. -/
theorem endpoint_holomorphicAt
    {E H T : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
    [TopologicalSpace T] [ChartedSpace H T] {IA : ModelWithCorners ℂ E H}
    (F : I × T → B.carrier) (L : T → C(I,X.carrier))
    (lift : ∀ a t, f (L a t) = F (t,a)) (horiz : ∀ a, P.Horizontal (L a))
    (a : T) (contin : ∀ t, ContinuousAt F (t,a)) (slice : ∀ b, Continuous (fun t => F (t,b)))
    (initial : MDifferentiableAt IA 𝓘(ℂ,X.model) (fun b => L b 0) a)
    (eval : ∀ t, MDifferentiableAt IA 𝓘(ℂ,B.model) (fun b => F (t,b)) a) :
    MDifferentiableAt IA 𝓘(ℂ,X.model) (fun b => L b 1) a := by
  obtain ⟨t, t0, mono, ⟨nmax,last⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i => (L a) ⁻¹' (P.chart i).source)
      (fun i => (P.chart i).open_source.preimage (L a).continuous)
      (fun r _ => mem_iUnion.2 ⟨L a r,P.center _⟩)
  suffices h : ∀ n, MDifferentiableAt IA 𝓘(ℂ,X.model) (fun b => L b (t n)) a by
    simpa only [last nmax le_rfl] using h nmax
  intro n
  induction n with
  | zero => simpa only [t0] using initial
  | succ n ih =>
    obtain ⟨i, hs⟩ := sub n
    let s := t n
    let r := t (n+1)
    let e := P.chart i
    have sr : s ≤ r := mono n.le_succ
    have src : L a s ∈ e.source := hs ⟨le_rfl,sr⟩
    let z (b : T) := (e (L b s)).2
    have dlabel : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Z.model)) 𝓘(ℂ,Z.model)
        Prod.snd (e (L a s)) := mdifferentiableAt_snd
    have dz : MDifferentiableAt IA 𝓘(ℂ,Z.model) z a := by
      let h := (P.forward i _ src).comp a ih
      exact dlabel.comp a h
    have label (u) (hu : u ∈ Icc s r) : (e (L a u)).2 = z a := by
      letI : PreconnectedSpace (Icc s r) :=
        isPreconnected_iff_preconnectedSpace.mp (preconnected_segment _ _)
      let labelMap : Icc s r → Z.carrier := fun x => (e (L a x.1)).2
      have lc : IsLocallyConstant labelMap := (IsLocallyConstant.iff_eventually_eq _).2 fun q =>
        continuous_subtype_val.continuousAt.eventually (horiz a i q.1 (hs q.2))
      exact lc.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨s,le_rfl,sr⟩
    let G (p : I × T) : B.carrier × Z.carrier := (F p,z p.2)
    have htgt : Icc s r ×ˢ {a} ⊆ G ⁻¹' e.target := by
      rintro ⟨u,b⟩ ⟨hu,hb⟩
      rw [mem_singleton_iff] at hb
      change b = a at hb
      subst b
      have he : G (u,a) = e (L a u) :=
        Prod.ext ((lift a u).symm.trans (P.projects i _ (hs hu)).symm) (label u hu).symm
      change G (u,a) ∈ e.target
      rw [he]
      exact e.map_source (hs hu)
    have germ : ∀ᶠ b in 𝓝 a, ∀ u ∈ Icc s r, G (u,b) ∈ e.target := by
      -- The tube lemma only needs continuity at the reference segment.
      have hg (p : I × T) (hp : p ∈ Icc s r ×ˢ {a}) : G ⁻¹' e.target ∈ 𝓝 p := by
        have hb : p.2 = a := hp.2
        have hc : ContinuousAt G p := (show ContinuousAt F p from by rw [← p.eta, hb]; exact contin p.1).prodMk
          ((hb.symm ▸ dz.continuousAt).comp continuous_snd.continuousAt)
        exact hc (e.open_target.mem_nhds (htgt hp))
      have hab : Icc s r ×ˢ {a} ⊆ interior (G ⁻¹' e.target) :=
        fun p hp => mem_interior_iff_mem_nhds.2 (hg p hp)
      obtain ⟨U,V,_,vopen,hU,hV,hUV⟩ := generalized_tube_lemma
        isClosed_Icc.isCompact isCompact_singleton isOpen_interior hab
      exact Filter.mem_of_superset (vopen.mem_nhds (hV (mem_singleton a))) fun b hb u hu =>
        show (u,b) ∈ G ⁻¹' e.target from interior_subset (hUV ⟨hU hu,hb⟩)
    have ns : ∀ᶠ b in 𝓝 a, L b s ∈ e.source :=
      ih.continuousAt (e.open_source.mem_nhds src)
    have eq : (fun b => L b r) =ᶠ[𝓝 a] fun b => e.symm (F (r,b),z b) := by
      filter_upwards [ns,germ] with b hb hbg
      exact P.eq_decode_on_interval sr i (L b) (horiz b)
        ⟨fun u => F (u,b),slice b⟩ (lift b) hb hbg
    have hr : G (r,a) ∈ e.target := htgt ⟨⟨sr,le_rfl⟩,mem_singleton a⟩
    have dh := (P.inverse i _ hr).comp a ((eval r).prodMk dz)
    exact dh.congr_of_eventuallyEq eq

/-- Global version for a continuous family of base paths. -/
theorem endpoint_holomorphic (F : C(I × A.carrier,B.carrier)) (L : A.carrier → C(I,X.carrier))
    (lift : ∀ a t, f (L a t) = F (t,a)) (horiz : ∀ a, P.Horizontal (L a))
    (a : A.carrier)
    (initial : MDifferentiableAt 𝓘(ℂ,A.model) 𝓘(ℂ,X.model) (fun b => L b 0) a)
    (eval : ∀ t, MDifferentiableAt 𝓘(ℂ,A.model) 𝓘(ℂ,B.model) (fun b => F (t,b)) a) :
    MDifferentiableAt 𝓘(ℂ,A.model) 𝓘(ℂ,X.model) (fun b => L b 1) a :=
  P.endpoint_holomorphicAt F L lift horiz a (fun _ => F.continuous.continuousAt)
    (fun _ => F.continuous.comp (continuous_id.prodMk continuous_const)) initial eval

end PlaqueAtlas
end NonlinearHodge.PaperGeometry.FlatCharts
