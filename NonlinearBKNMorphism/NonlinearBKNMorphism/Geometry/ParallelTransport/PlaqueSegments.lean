import NonlinearBKNMorphism.Geometry.ParallelTransport.CompleteFlatProducts

/-! # Only continuation along coordinate line segments is needed -/

noncomputable section
open Set Filter Topology
open scoped Manifold Topology unitInterval

namespace NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas

universe u
variable {X B Y Z : ComplexManifold.{u}} {f : X.carrier → B.carrier}
  (P : PlaqueAtlas X B Z f) (R : RadialPatch B)

/-- The straight path in a radial coordinate neighborhood, viewed in the base. -/
def RadialPatch.line (a b : R.baseSet) : Path a.val b.val where
  toFun t := (R.segment (t,(a,b))).val
  continuous_toFun := continuous_subtype_val.comp (R.segment.continuous.comp
    (continuous_id.prodMk continuous_const))
  source' := congrArg Subtype.val (R.segment_start a b)
  target' := congrArg Subtype.val (R.segment_finish a b)

/-- Only these smooth coordinate segments are needed by the continuation argument. -/
def HasSegmentLifts : Prop :=
  ∀ a b : R.baseSet, ∀ x, f x = a.val → Nonempty (P.PathLift (R.line a b).toContinuousMap x)

theorem line_radial (b : R.baseSet) :
    (R.line ⟨R.center,R.center_mem⟩ b).toContinuousMap = outgoing R b.val :=
  DFunLike.ext _ _ fun t => R.segment_radial b t

def PathLift.rebase {γ η : C(I,B.carrier)} {x : X.carrier} (L : P.PathLift γ x)
    (h : γ = η) : P.PathLift η x where
  curve := L.curve
  horizontal := L.horizontal
  projects := L.projects.trans (congrArg DFunLike.coe h)
  start := L.start

def PathLift.reverse {γ : C(I,B.carrier)} {x : X.carrier} (L : P.PathLift γ x) :
    P.PathLift (γ.comp ⟨_,unitInterval.continuous_symm⟩) (L.curve 1) where
  curve := L.curve.comp ⟨_,unitInterval.continuous_symm⟩
  horizontal := PlaqueAtlas.Horizontal.comp P L.horizontal unitInterval.continuous_symm
  projects := funext fun t => congr_fun L.projects (unitInterval.symm t)
  start := by simp

def PathLift.const (x : X.carrier) : P.PathLift (.const I (f x)) x where
  curve := .const I x
  horizontal _ _ _ := Eventually.of_forall fun _ => rfl
  projects := rfl
  start := rfl

/-- Lifts of straight segments provide both transports used in the
product chart. No lift of a general continuous path is needed here. -/
def RadialLifts.ofSegments (segment : P.HasSegmentLifts R) : P.RadialLifts R where
  out b x hx := by
    by_cases hb : b ∈ R.baseSet
    · have H := segment ⟨R.center,R.center_mem⟩ ⟨b,hb⟩ x hx
      rwa [line_radial R ⟨b,hb⟩] at H
    · have eq : outgoing R b = .const I (f x) :=
        DFunLike.ext _ _ fun t => (R.outside b hb t).trans hx.symm
      rw [eq]
      exact ⟨PathLift.const P x⟩
  back x := by
    by_cases hx : f x ∈ R.baseSet
    · let a : R.baseSet := ⟨f x,hx⟩
      let b : R.baseSet := ⟨R.center,R.center_mem⟩
      have rev : (R.line a b).toContinuousMap = incoming R (f x) := by
        apply DFunLike.ext
        intro t
        rw [show incoming R (f x) t = R.radial (unitInterval.symm t,f x) from by
          simp [incoming,hx,outgoing]]
        exact (congrArg Subtype.val (R.segment_reverse a b t).symm).trans (R.segment_radial a _)
      rw [← rev]
      exact segment a b x rfl
    · rw [show incoming R (f x) = .const I (f x) by simp [incoming,hx]]
      exact ⟨PathLift.const P x⟩

private def baseFamily (a b : R.baseSet) (t : I) : Path R.center b.val :=
  (R.line ⟨R.center,R.center_mem⟩ (R.segment (t,(b,a)))).trans (R.line (R.segment (t,(b,a))) b)

private theorem baseFamily_continuous (a b : R.baseSet) :
    Continuous (fun p : I × I => baseFamily R a b p.1 p.2) := by
  refine Path.trans_continuous_family
    (fun t : I => R.line ⟨R.center,R.center_mem⟩ (R.segment (t,(b,a)))) ?_
    (fun t : I => R.line (R.segment (t,(b,a))) b) ?_
  · change Continuous (fun p : I × I => (R.segment (p.2,(⟨R.center,R.center_mem⟩,
      R.segment (p.1,(b,a))))).val)
    exact continuous_subtype_val.comp (R.segment.continuous.comp
      (continuous_snd.prodMk (continuous_const.prodMk
        (R.segment.continuous.comp (continuous_fst.prodMk continuous_const)))))
  · change Continuous (fun p : I × I => (R.segment (p.2,(R.segment (p.1,(b,a)),b))).val)
    exact continuous_subtype_val.comp (R.segment.continuous.comp
      (continuous_snd.prodMk
        ((R.segment.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_const)))

private def liftedFamily (compat : P.Compatible) {a b : R.baseSet} {x : X.carrier}
    (L₀ : P.PathLift (R.line ⟨R.center,R.center_mem⟩ a).toContinuousMap x)
    (L₁ : P.PathLift (R.line a b).toContinuousMap (L₀.curve 1)) :
    P.PathLift ((R.line ⟨R.center,R.center_mem⟩ a).trans (R.line a b)).toContinuousMap x := by
  letI := P.plaqueTopology
  let p₀ : Path (⟨x⟩ : PlaquePoint X) ⟨L₀.curve 1⟩ :=
    ⟨⟨_,P.continuous_of_horizontal L₀.curve.continuous L₀.horizontal⟩,
      congrArg PlaquePoint.mk L₀.start,rfl⟩
  let p₁ : Path (⟨L₀.curve 1⟩ : PlaquePoint X) ⟨L₁.curve 1⟩ :=
    ⟨⟨_,P.continuous_of_horizontal L₁.curve.continuous L₁.horizontal⟩,
      congrArg PlaquePoint.mk L₁.start,rfl⟩
  let p := p₀.trans p₁
  have hc : Continuous (fun t => (p t).val) :=
    P.plaque_to_original_continuous.comp p.continuous
  refine { curve := ⟨_,hc⟩
           horizontal := P.horizontal_of_continuous compat p.continuous
           projects := ?_
           start := congrArg PlaquePoint.val p.source }
  funext t
  change f ((p₀.trans p₁ t).val) = ((R.line _ a).trans (R.line a b)) t
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact congr_fun L₀.projects _
  · exact congr_fun L₁.projects _

private theorem liftedFamily_end (compat : P.Compatible) {a b : R.baseSet} {x : X.carrier}
    (L₀ : P.PathLift (R.line ⟨R.center,R.center_mem⟩ a).toContinuousMap x)
    (L₁ : P.PathLift (R.line a b).toContinuousMap (L₀.curve 1)) :
    (P.liftedFamily R compat L₀ L₁).curve 1 = L₁.curve 1 := by
  unfold liftedFamily
  simp only [ContinuousMap.coe_mk,Path.target]

/-- Transport from the center to b agrees with transport through any
intermediate point a. The comparison homotopy lifts one segment at a time. -/
theorem segment_endpoint (compat : P.Compatible) (segment : P.HasSegmentLifts R)
    (F : CenterFiber X B Y f R.center) (a b : R.baseSet) (y : Y.carrier)
    (L : P.PathLift (R.line a b).toContinuousMap
      (P.unflatten R F (RadialLifts.ofSegments P R segment) (a.val,y))) :
    L.curve 1 = P.unflatten R F (RadialLifts.ofSegments P R segment) (b.val,y) := by
  let lives := RadialLifts.ofSegments P R segment
  let w (t : I) := R.segment (t,(b,a))
  let A (t : I) := P.outgoingLift R F lives (w t).val y
  let A' (t : I) : P.PathLift (R.line ⟨R.center,R.center_mem⟩ (w t)).toContinuousMap (F.atCenter y) :=
    PathLift.rebase P (A t) (line_radial R (w t)).symm
  have Ae (t : I) : (A' t).curve = (A t).curve := rfl
  let D (t : I) : P.PathLift (R.line (w t) b).toContinuousMap ((A' t).curve 1) :=
    (segment (w t) b ((A' t).curve 1)
      ((congr_fun (A' t).projects 1).trans (R.line _ _).target)).some
  let M (t : I) := P.liftedFamily R compat (A' t) (D t)
  let J : (baseFamily R a b 0).toContinuousMap.HomotopyRel
      (baseFamily R a b 1).toContinuousMap {0,1} := {
    toFun := fun p => baseFamily R a b p.1 p.2
    continuous_toFun := baseFamily_continuous R a b
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := by
      intro t s hs
      rcases hs with h|h
      · have eq : s = 0 := h
        change baseFamily R a b t s = baseFamily R a b 0 s
        rw [eq,(baseFamily R a b t).source,(baseFamily R a b 0).source]
      · have eq : s = 1 := h
        change baseFamily R a b t s = baseFamily R a b 0 s
        rw [eq,(baseFamily R a b t).target,(baseFamily R a b 0).target] }
  have he := P.horizontal_monodromy compat J (fun t => (M t).curve)
    (fun t => (M t).horizontal) (fun t s => congr_fun (M t).projects s)
    (fun t => (M t).start.trans (M 0).start.symm) 1
  rw [P.liftedFamily_end R compat, P.liftedFamily_end R compat] at he
  have w₀ : w 0 = b := R.segment_start b a
  have w₁ : w 1 = a := R.segment_finish b a
  have init (t : I) : (D t).curve 0 = P.unflatten R F lives ((w t).val,y) := by
    rw [(D t).start,Ae]
    rfl
  have left : (D 1).curve 1 = L.curve 1 := by
    have h := P.horizontal_eq_of_same_start compat (D 1).curve.continuous L.curve.continuous
      (D 1).horizontal L.horizontal
      (by
        rw [(D 1).projects,L.projects]
        rw [w₁]) 0
      (by rw [init,w₁,L.start])
    exact congr_fun h 1
  have right : (D 0).curve 1 = P.unflatten R F lives (b.val,y) := by
    let x₀ := P.unflatten R F lives (b.val,y)
    have e := P.horizontal_eq_of_same_start compat (D 0).curve.continuous
      (continuous_const : Continuous fun _ : I => x₀) (D 0).horizontal
      (fun _ _ _ => Eventually.of_forall fun _ => rfl) (by
        funext t
        rw [(D 0).projects,w₀]
        change (R.segment (t,(b,b))).val = f x₀
        rw [R.segment_refl,P.unflatten_projects R F lives b.property]) 0
      (by rw [init,w₀])
    exact congr_fun e 1
  exact left.symm.trans (he.trans right)

/-- Once segment lifting is available, the inverse chart follows the
pointwise horizontal plaque through each of its points. -/
theorem segment_unflatten_plaque (compat : P.Compatible) (seg : P.HasSegmentLifts R)
    (F : CenterFiber X B Y f R.center) (b : R.baseSet) (y : Y.carrier) (i : X.carrier)
    (hi : P.unflatten R F (RadialLifts.ofSegments P R seg) (b.val,y) ∈ (P.chart i).source) :
    (fun t => P.unflatten R F (RadialLifts.ofSegments P R seg) (t,y)) =ᶠ[𝓝 b.val]
      (P.decode i (P.unflatten R F (RadialLifts.ofSegments P R seg) (b.val,y))) := by
  let L := RadialLifts.ofSegments P R seg
  let x := P.unflatten R F L (b.val,y)
  let e := P.chart i
  let z := (e x).2
  let G (p : I × R.baseSet) : B.carrier × Z.carrier := ((R.segment (p.1,(b,p.2))).val,z)
  have hG : Continuous G := (continuous_subtype_val.comp (R.segment.continuous.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))).prodMk continuous_const
  have hb : f x = b.val := P.unflatten_projects R F L b.property
  have htgt : (Set.univ : Set I) ×ˢ {b} ⊆ G ⁻¹' e.target := by
    rintro ⟨t,q⟩ ⟨_,hq⟩
    have eq : q = b := hq
    subst q
    change ((R.segment (t,(b,b))).val,z) ∈ e.target
    rw [R.segment_refl,← hb,← P.projects i _ hi]
    exact e.map_source hi
  obtain ⟨U,W,_,oW,iU,bW,sub⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (e.open_target.preimage hG) htgt
  have hh : ∀ᶠ q : R.baseSet in 𝓝 b, P.unflatten R F L (q.val,y) = P.decode i x q.val := by
    filter_upwards [oW.mem_nhds (bW (mem_singleton b))] with q hq
    obtain ⟨c⟩ := seg b q x hb
    have eq := P.eq_decode_on_interval (s := (0 : I)) (t := (1 : I)) zero_le_one i c.curve c.horizontal
      (R.line b q).toContinuousMap (congr_fun c.projects) (c.start.symm ▸ hi) (by
        intro r _
        rw [c.start]
        exact (show (r,q) ∈ G ⁻¹' e.target from sub ⟨iU trivial,hq⟩))
    rw [show (R.line b q).toContinuousMap 1 = q.val from (R.line b q).target,c.start] at eq
    exact (P.segment_endpoint R compat seg F b q y c).symm.trans eq
  have h' := (eventually_nhds_subtype_iff R.baseSet b (fun t =>
    P.unflatten R F L (t,y) = P.decode i x t)).mp hh
  exact nhdsWithin_eq_nhds.2 (R.open_baseSet.mem_nhds b.property) ▸ h'

/-- Straight segment lifting suffices to recover the original splitting
as the horizontal derivative of the complete fiber chart. -/
theorem segment_unflatten_horizontal (compat : P.Compatible) (seg : P.HasSegmentLifts R)
    (F : CenterFiber X B Y f R.center)
    (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
    (hs : P.HorizontalFor split) (b : R.baseSet) (y : Y.carrier) (v : B.model) :
    mfderiv 𝓘(ℂ,B.model) 𝓘(ℂ,X.model)
      (fun t => P.unflatten R F (RadialLifts.ofSegments P R seg) (t,y)) b.val v =
      (split (P.unflatten R F (RadialLifts.ofSegments P R seg) (b.val,y))).val v := by
  let L := RadialLifts.ofSegments P R seg
  let x := P.unflatten R F L (b.val,y)
  have proj : f x = b.val := P.unflatten_projects R F L b.property
  have src : x ∈ (P.chart x).source := P.center x
  have germ := P.segment_unflatten_plaque R compat seg F b y x src
  let e := P.chart x
  have near : ∀ᶠ t in 𝓝 b.val, (t,(e x).2) ∈ e.target := proj ▸ P.decode_target src
  have mem : (b.val,(e x).2) ∈ e.target :=
    mem_of_mem_nhds (s := (fun t : B.carrier => (t,(e x).2)) ⁻¹' e.target) near
  have hd : P.decode x x b.val = x := proj ▸ P.decode_self src
  rw [germ.mfderiv_eq]
  exact (hs x b.val (e x).2 mem v).trans
    (congrArg (fun w : X.carrier => ((split w).val v : X.model)) hd)

/-- The full horizontal product atlas uses only straight segment lifts
in the chosen coordinate balls. -/
def horizontalProducts_of_segments
    (split : ∀ x, TangentSequence.HorizontalLift (E := X.model) (B := B.model) f x)
    (hs : P.HorizontalFor split) (patch : B.carrier → RadialPatch B)
    (center : ∀ b, (patch b).center = b)
    (F : ∀ b, CenterFiber X B Y f (patch b).center)
    (segment : ∀ b, P.HasSegmentLifts (patch b)) :
    HorizontalProducts X B Y f split B.carrier := by
  let compat := P.compatible_of_horizontalFor split hs
  let L (b : B.carrier) := RadialLifts.ofSegments P (patch b) (segment b)
  exact {
    chart b := P.trivialization (patch b) (F b) (L b) compat
    indexAt := id
    covers b := Eq.mp (congrArg (fun t => t ∈ (patch b).baseSet) (center b))
      (patch b).center_mem
    forward b _ h := P.flatten_holomorphic (patch b) (F b) (L b) h
    inverse b _ h := P.unflatten_holomorphic (patch b) (F b) (L b) h.1
    horizontal b t ht y v := P.segment_unflatten_horizontal (patch b) compat
      (segment b) (F b) split hs ⟨t,ht⟩ y v }

end NonlinearHodge.PaperGeometry.FlatCharts.PlaqueAtlas
