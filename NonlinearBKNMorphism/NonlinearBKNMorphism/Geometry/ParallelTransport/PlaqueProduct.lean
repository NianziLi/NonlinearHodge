import NonlinearBKNMorphism.Geometry.ParallelTransport.PlaqueSections

/-! # Holomorphic product charts from horizontal continuation -/

noncomputable section
open Set Filter Topology
open scoped Manifold unitInterval Topology

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f)

local notation "IX" => 𝓘(ℂ,X.model)
local notation "IB" => 𝓘(ℂ,B.model)
local notation "IY" => 𝓘(ℂ,Y.model)
local notation "IP" => ModelWithCorners.prod 𝓘(ℂ,B.model) 𝓘(ℂ,Y.model)

/-- A simply connected coordinate neighborhood, with paths from its center
that are holomorphic in the endpoint at every fixed time. -/
structure RadialPatch (B : ComplexManifold.{u}) where
  baseSet : Set B.carrier
  open_baseSet : IsOpen baseSet
  center : B.carrier
  center_mem : center ∈ baseSet
  [simplyConnected : SimplyConnectedSpace baseSet]
  [locPath : LocallyPathConnectedSpace baseSet]
  radial : I × B.carrier → B.carrier
  time : ∀ b, Continuous (fun t => radial (t,b))
  joint : ∀ b ∈ baseSet, ∀ t, ContinuousAt radial (t,b)
  hol : ∀ b ∈ baseSet, ∀ t, MDifferentiableAt 𝓘(ℂ,B.model) 𝓘(ℂ,B.model) (fun c => radial (t,c)) b
  start : ∀ b, radial (0,b) = center
  finish : ∀ b ∈ baseSet, radial (1,b) = b
  stays : ∀ b ∈ baseSet, ∀ t, radial (t,b) ∈ baseSet
  outside : ∀ b ∉ baseSet, ∀ t, radial (t,b) = center
  segment : C(I × (baseSet × baseSet),baseSet)
  segment_start : ∀ a b, segment (0,(a,b)) = a
  segment_finish : ∀ a b, segment (1,(a,b)) = b
  segment_reverse : ∀ a b t, segment (unitInterval.symm t,(b,a)) = segment (t,(a,b))
  segment_refl : ∀ a t, segment (t,(a,a)) = a
  segment_radial : ∀ (b : baseSet) (t : I), (segment (t,(⟨center,center_mem⟩,b))).val = radial (t,b.val)

attribute [instance] RadialPatch.simplyConnected RadialPatch.locPath

/-- A holomorphic identification of the center fiber with the model fiber. -/
structure CenterFiber (X B Y : ComplexManifold.{u}) (f : X.carrier → B.carrier) (s : B.carrier) where
  atCenter : Y.carrier → X.carrier
  label : X.carrier → Y.carrier
  over : ∀ y, f (atCenter y) = s
  left : ∀ y, label (atCenter y) = y
  right : ∀ x, f x = s → atCenter (label x) = x
  holLift : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,X.model) atCenter
  holLabel : ∀ x, f x = s → MDifferentiableAt 𝓘(ℂ,X.model) 𝓘(ℂ,Y.model) label x

variable (R : RadialPatch B) (F : CenterFiber X B Y f R.center)

def outgoing (b : B.carrier) : C(I,B.carrier) := ⟨_,R.time b⟩

def incoming (b : B.carrier) : C(I,B.carrier) := by
  classical
  exact if hb : b ∈ R.baseSet then (outgoing R b).comp ⟨_,unitInterval.continuous_symm⟩ else .const I b

theorem incoming_start (b : B.carrier) : incoming R b 0 = b := by
  unfold incoming
  split_ifs with hb
  · simpa [outgoing] using R.finish b hb
  · rfl

/-- The two families of radial paths used to build the chart, with
lift existence from arbitrary initial points on the appropriate fiber. -/
structure RadialLifts where
  out : ∀ b x, f x = R.center → Nonempty (P.PathLift (outgoing R b) x)
  back : ∀ x, Nonempty (P.PathLift (incoming R (f x)) x)

def RadialLifts.ofComplete (complete : P.HasPathLifts) : P.RadialLifts R where
  out b _ hx := complete _ _ (hx.trans (R.start b).symm)
  back x := complete _ _ (incoming_start R (f x)).symm

variable (lifts : P.RadialLifts R)

def outgoingLift (b : B.carrier) (y : Y.carrier) :
    P.PathLift (outgoing R b) (F.atCenter y) :=
  (lifts.out b _ (F.over y)).some

def incomingLift (x : X.carrier) : P.PathLift (incoming R (f x)) x :=
  (lifts.back x).some

/-- The inverse product chart sends y along the radial path to b. -/
def unflatten (p : B.carrier × Y.carrier) : X.carrier := (P.outgoingLift R F lifts p.1 p.2).curve 1

/-- Transport back to the center defines the forward product chart. -/
def flatten (x : X.carrier) : B.carrier × Y.carrier :=
  (f x,F.label ((P.incomingLift R lifts x).curve 1))

theorem unflatten_projects {p : B.carrier × Y.carrier} (hb : p.1 ∈ R.baseSet) :
    f (P.unflatten R F lifts p) = p.1 :=
  (congr_fun (P.outgoingLift R F lifts p.1 p.2).projects 1).trans (R.finish _ hb)

private theorem incoming_end {b : B.carrier} (hb : b ∈ R.baseSet) : incoming R b 1 = R.center := by
  simpa [incoming, hb, outgoing] using R.start b

private theorem inverse_endpoint (compat : P.Compatible) {b : B.carrier} (hb : b ∈ R.baseSet)
    {x y : X.carrier} {γ : C(I,B.carrier)} (a : P.PathLift (outgoing R b) x) (c : P.PathLift γ y)
    (hγ : γ = incoming R b) (he : a.curve 1 = y) : c.curve 1 = x := by
  have eq := P.horizontal_eq_of_same_start compat
    (a.curve.continuous.comp unitInterval.continuous_symm) c.curve.continuous
    (PlaqueAtlas.Horizontal.comp P (g := unitInterval.symm) a.horizontal unitInterval.continuous_symm) c.horizontal
    (by
      funext t
      exact (congr_fun a.projects (unitInterval.symm t)).trans
        (by simpa [hγ,incoming, hb] using (congr_fun c.projects t).symm)) 0
    (by simpa using he.trans c.start.symm)
  simpa using (congr_fun eq 1).symm.trans (by simpa using a.start)

theorem flatten_unflatten (compat : P.Compatible)
    {p : B.carrier × Y.carrier} (hb : p.1 ∈ R.baseSet) :
    P.flatten R F lifts (P.unflatten R F lifts p) = p := by
  rcases p with ⟨b,y⟩
  let a := P.outgoingLift R F lifts b y
  let x := P.unflatten R F lifts (b,y)
  have fx : f x = b := P.unflatten_projects R F lifts hb
  have he := P.inverse_endpoint R compat hb a (P.incomingLift R lifts x)
    (congrArg (incoming R) fx) rfl
  exact Prod.ext fx ((congrArg F.label he).trans (F.left y))

theorem unflatten_flatten (compat : P.Compatible) {x : X.carrier} (hx : f x ∈ R.baseSet) :
    P.unflatten R F lifts (P.flatten R F lifts x) = x := by
  let c := P.incomingLift R lifts x
  let x₀ := c.curve 1
  have hx₀ : f x₀ = R.center := (congr_fun c.projects 1).trans (incoming_end R hx)
  let a := P.outgoingLift R F lifts (f x) (F.label x₀)
  have eq := P.horizontal_eq_of_same_start compat
    (c.curve.continuous.comp unitInterval.continuous_symm) a.curve.continuous
    (PlaqueAtlas.Horizontal.comp P (g := unitInterval.symm) c.horizontal unitInterval.continuous_symm) a.horizontal
    (by
      funext t
      exact (congr_fun c.projects (unitInterval.symm t)).trans
        (by simpa [incoming, hx] using (congr_fun a.projects t).symm)) 0
    (by simpa only [Function.comp_apply,unitInterval.symm_zero,a.start] using (F.right x₀ hx₀).symm)
  exact (congr_fun eq 1).symm.trans (by simpa using c.start)

theorem unflatten_holomorphic {p : B.carrier × Y.carrier} (hb : p.1 ∈ R.baseSet) :
    MDifferentiableAt IP IX (P.unflatten R F lifts) p := by
  let G (q : I × (B.carrier × Y.carrier)) := R.radial (q.1,q.2.1)
  let L (q : B.carrier × Y.carrier) := (P.outgoingLift R F lifts q.1 q.2).curve
  have hd : MDifferentiableAt IP IY Prod.snd p := mdifferentiableAt_snd
  have hf : MDifferentiableAt IP IB Prod.fst p := mdifferentiableAt_fst
  have init : (fun q => L q 0) = F.atCenter ∘ Prod.snd :=
    funext fun q => (P.outgoingLift R F lifts q.1 q.2).start
  refine P.endpoint_holomorphicAt (IA := IP) G L
    (fun q t => congr_fun (P.outgoingLift R F lifts q.1 q.2).projects t)
    (fun q => (P.outgoingLift R F lifts q.1 q.2).horizontal) p
    (fun t => ContinuousAt.comp (f := fun q : I × (B.carrier × Y.carrier) => (q.1,q.2.1))
      (R.joint p.1 hb t) (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt)
    (fun q => R.time q.1) ?_ (fun t => (R.hol p.1 hb t).comp p hf)
  rw [init]
  exact (F.holLift p.2).comp p hd

include P in
private theorem pullback_incoming_eq (t : I) {x : X.carrier} (hx : f x ∈ R.baseSet) :
    (fun y => incoming R (f y) t) =ᶠ[𝓝 x] fun y => R.radial (unitInterval.symm t,f y) := by
  filter_upwards [P.continuous_projection.continuousAt (R.open_baseSet.mem_nhds hx)] with y hy
  change f y ∈ R.baseSet at hy
  simp [incoming,hy,outgoing]

theorem flatten_holomorphic (hx : f x ∈ R.baseSet) :
    MDifferentiableAt IX IP (P.flatten R F lifts) x := by
  let L (y : X.carrier) := (P.incomingLift R lifts y).curve
  have pj : MDifferentiableAt IX IB f x := by
    have hx' := P.center x
    have d : MDifferentiableAt (𝓘(ℂ,B.model).prod 𝓘(ℂ,Z.model)) IB Prod.fst (P.chart x x) :=
      mdifferentiableAt_fst
    refine (d.comp x (P.forward x x hx')).congr_of_eventuallyEq ?_
    exact Filter.mem_of_superset ((P.chart x).open_source.mem_nhds hx') fun _ h =>
      (P.projects x _ h).symm
  have E : MDifferentiableAt IX IX (fun y => L y 1) x := by
    apply P.endpoint_holomorphicAt (fun q : I × X.carrier => incoming R (f q.2) q.1) L
      (fun y t => congr_fun (P.incomingLift R lifts y).projects t)
      (fun y => (P.incomingLift R lifts y).horizontal) x
    · intro t
      have eq : (fun q : I × X.carrier => incoming R (f q.2) q.1) =ᶠ[𝓝 (t,x)]
          fun q => R.radial (unitInterval.symm q.1,f q.2) := by
        filter_upwards [(P.continuous_projection.comp continuous_snd).continuousAt
          (R.open_baseSet.mem_nhds hx)] with q hq
        change f q.2 ∈ R.baseSet at hq
        simp [incoming,hq,outgoing]
      have hc₀ : ContinuousAt (fun q : I × X.carrier => (unitInterval.symm q.1,f q.2)) (t,x) :=
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (P.continuous_projection.comp continuous_snd)).continuousAt
      have hc : ContinuousAt (fun q : I × X.carrier => R.radial (unitInterval.symm q.1,f q.2)) (t,x) :=
        ContinuousAt.comp (f := fun q : I × X.carrier => (unitInterval.symm q.1,f q.2))
          (R.joint (f x) hx (unitInterval.symm t)) hc₀
      exact hc.congr eq.symm
    · exact fun y => (incoming R (f y)).continuous
    · exact mdifferentiableAt_id.congr_of_eventuallyEq
        (Eventually.of_forall fun y => (P.incomingLift R lifts y).start)
    · intro t
      exact ((R.hol _ hx (unitInterval.symm t)).comp x pj).congr_of_eventuallyEq
        (P.pullback_incoming_eq R t hx)
  have hx₀ : f (L x 1) = R.center :=
    (congr_fun (P.incomingLift R lifts x).projects 1).trans (incoming_end R hx)
  exact pj.prodMk ((F.holLabel _ hx₀).comp x E)

/-- A product chart over the entire neighborhood, built from local
Frobenius charts and path continuation. -/
def trivialization (compat : P.Compatible) : Bundle.Trivialization Y.carrier f where
  toFun := P.flatten R F lifts
  invFun := P.unflatten R F lifts
  source := f ⁻¹' R.baseSet
  target := R.baseSet ×ˢ univ
  baseSet := R.baseSet
  open_baseSet := R.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl
  map_source' _ hx := ⟨hx,mem_univ _⟩
  map_target' p hb := by
    change f (P.unflatten R F lifts p) ∈ R.baseSet
    rw [P.unflatten_projects R F lifts hb.1]
    exact hb.1
  left_inv' _ hx := P.unflatten_flatten R F lifts compat hx
  right_inv' _ hb := P.flatten_unflatten R F lifts compat hb.1
  open_source := R.open_baseSet.preimage P.continuous_projection
  open_target := R.open_baseSet.prod isOpen_univ
  continuousOn_toFun _ hx := (P.flatten_holomorphic R F lifts hx).continuousAt.continuousWithinAt
  continuousOn_invFun _ hp := (P.unflatten_holomorphic R F lifts hp.1).continuousAt.continuousWithinAt

variable (complete : P.HasPathLifts)

local notation "lifts₀" => RadialLifts.ofComplete P R complete

/-- On each radial neighborhood, the transported points locally remain
in one horizontal plaque even when we vary the endpoint in the base. -/
theorem unflatten_plaque (compat : P.Compatible) {b : B.carrier} (hb : b ∈ R.baseSet)
    (y : Y.carrier) (i : X.carrier) (hi : P.unflatten R F lifts₀ (b,y) ∈ (P.chart i).source) :
    (fun t => P.unflatten R F lifts₀ (t,y)) =ᶠ[𝓝 b]
      (P.decode i (P.unflatten R F lifts₀ (b,y))) := by
  let j : C(R.baseSet,B.carrier) := ⟨Subtype.val,continuous_subtype_val⟩
  let b₀ : R.baseSet := ⟨R.center,R.center_mem⟩
  obtain ⟨g,⟨g₀,over,hg⟩,_⟩ :=
    P.existsUnique_horizontal_lift compat j b₀ (F.atCenter y) (F.over y)
      (fun γ hγ => complete (j.comp γ) (F.atCenter y) ((F.over y).trans (congrArg Subtype.val hγ).symm))
  have same (t : R.baseSet) : g t = P.unflatten R F lifts₀ (t.val,y) := by
    let p : C(I,R.baseSet) :=
      ⟨fun r => ⟨R.radial (r,t.val),R.stays t.val t.property r⟩,
        (R.time t.val).subtype_mk _⟩
    let L := P.outgoingLift R F lifts₀ t.val y
    have p₀ : p 0 = b₀ := Subtype.ext (R.start t.val)
    have p₁ : p 1 = t := Subtype.ext (R.finish t.val t.property)
    have e := P.horizontal_eq_of_same_start compat (g.continuous.comp p.continuous)
      L.curve.continuous (PlaqueAtlas.Horizontal.comp P hg p.continuous) L.horizontal
      (by
        funext r
        exact (congr_fun over (p r)).trans (congr_fun L.projects r).symm) 0
      ((congrArg g p₀).trans (g₀.trans L.start.symm))
    have h := congr_fun e (1 : I)
    change g (p 1) = _ at h
    exact (congrArg g p₁).symm.trans h
  let a : R.baseSet := ⟨b,hb⟩
  have ga : g a = P.unflatten R F lifts₀ (b,y) := same a
  have hsrc : g a ∈ (P.chart i).source := ga.symm ▸ hi
  have he := P.horizontal_germ g.continuous hg a i hsrc
  have hh : ∀ᶠ t : R.baseSet in 𝓝 a, P.unflatten R F lifts₀ (t.val,y) =
      P.decode i (P.unflatten R F lifts₀ (b,y)) t.val := by
    filter_upwards [he] with t ht
    change g t = P.decode i (g a) (f (g t)) at ht
    rw [show f (g t) = t.val from congr_fun over t, same t, ga] at ht
    exact ht
  have h' := (eventually_nhds_subtype_iff R.baseSet a (fun t =>
    P.unflatten R F lifts₀ (t,y) = P.decode i (P.unflatten R F lifts₀ (b,y)) t)).mp hh
  exact nhdsWithin_eq_nhds.2 (R.open_baseSet.mem_nhds hb) ▸ h'

/-- The horizontal derivative has the original connection's prescribed value. -/
theorem unflatten_horizontal (compat : P.Compatible)
    (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
    (hs : P.HorizontalFor split) {b : B.carrier} (hb : b ∈ R.baseSet)
    (y : Y.carrier) (v : B.model) :
    mfderiv IB IX (fun t => P.unflatten R F lifts₀ (t,y)) b v =
      (split (P.unflatten R F lifts₀ (b,y))).val v := by
  let x := P.unflatten R F lifts₀ (b,y)
  have proj : f x = b := P.unflatten_projects R F lifts₀ hb
  have src : x ∈ (P.chart x).source := P.center x
  have germ := P.unflatten_plaque R F complete compat hb y x src
  let e := P.chart x
  let d := P.decode x x
  have near : ∀ᶠ t in 𝓝 b, (t,(e x).2) ∈ e.target := proj ▸ P.decode_target src
  have mem : (b,(e x).2) ∈ e.target :=
    mem_of_mem_nhds (s := (fun t : B.carrier => (t,(e x).2)) ⁻¹' e.target) near
  have hd : d b = x := proj ▸ P.decode_self src
  have eq := hs x b (e x).2 mem v
  rw [germ.mfderiv_eq]
  exact eq.trans (congrArg (fun w : X.carrier => ((split w).val v : X.model)) hd)

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
