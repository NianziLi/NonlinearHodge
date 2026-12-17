import ComplexFiberBundle.Geometry.HodgeVariation.TwoFamilyDisks
import ComplexFiberBundle.Geometry.HodgeVariation.CommonCurveCoordinates

noncomputable section
open Filter Topology Set
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
namespace ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
open SurfaceMarking DeRhamCharts DeRhamCharts.SliceCoordinates

set_option maxHeartbeats 2400000
variable {Y S : Type*} [TopologicalSpace Y] [TopologicalSpace S] {f : Y → S}
  (A : SmoothProjectiveCurves f) (hn : ∀ t, Nonempty (CurveFiber f t)) (s : S)

/-- The total-space coordinate supplied by a slice of the projective embedding. -/
def total {t : S} {d n : ℕ} (P : Presentation f t d n)
    (a : Slice (locus f P.e P.j)) (hf : Continuous f) :
    OpenPartialHomeomorph Y (Base d × ℂ) where
  toFun := P.coordinates a
  invFun := P.point a
  source := active P a
  target := domain P a
  map_source' := fun _ hx => coordinate_mem P a hx
  map_target' := fun _ hz => (point_spec P a hz).1
  left_inv' := fun _ hx => inverse_point P a hx
  right_inv' := fun _ hz => (point_spec P a hz).2
  open_source := active_open P a hf
  open_target := domain_open P a
  continuousOn_toFun := fun _ hx => (coordinates_continuous P a hf hx).continuousWithinAt
  continuousOn_invFun := point_continuous P a

/-- Holomorphic chart changes on the whole total space near the middle fiber. -/
theorem total_hol (a b : ↥(A.localChart s).charts) {y : Y}
    (ha : y ∈ active (A.localChart s) a.val) (hb : y ∈ active (A.localChart s) b.val) :
    let e := fun i : ↥(A.localChart s).charts => total (A.localChart s) i.val A.continuous
    AnalyticAt ℂ (e b ∘ (e a).symm) (e a y) := by
  let P := A.localChart s
  have h : P.point a.val (P.coordinates a.val y) ∈ active P b.val := by
    rw [inverse_point P a.val ha]
    exact hb
  have hd := transition_near P a.val A.continuous P b.val (A.compatible s s)
    a.property b.property (coordinate_mem P a.val ha) h
  obtain ⟨U,hU,ho,hu⟩ := _root_.eventually_nhds_iff.mp hd
  exact differentiableOn_analyticOnNhd ho (f := fun z => P.coordinates b.val (P.point a.val z))
    (fun z hz => (hU z hz).differentiableWithinAt) _ hu

/-- Fiber charts use the same projective affine coordinate as the total-space charts.
The scalar offsets in the two charts need not agree. -/
theorem disc_hol (r t : S) (a : ↥(A.localChart r).charts) (b : ↥(A.localChart t).charts)
    (c d : ℂ) (x : CurveFiber f s)
    (hi : x ∈ (Common.disc (A.localChart r) a.val c hn A.continuous s).source)
    (hj : x ∈ (Common.disc (A.localChart t) b.val d hn A.continuous s).source) :
    let e := Common.disc (A.localChart r) a.val c hn A.continuous s
    let g := Common.disc (A.localChart t) b.val d hn A.continuous s
    AnalyticAt ℂ (g ∘ e.symm) (e x) := by
  let e := Common.disc (A.localChart r) a.val c hn A.continuous s
  let g := Common.disc (A.localChart t) b.val d hn A.continuous s
  let U := e.target ∩ e.symm ⁻¹' g.source
  have ho : IsOpen U := e.symm.isOpen_inter_preimage g.open_source
  have hu : e x ∈ U := ⟨e.map_source hi,by rw [mem_preimage,e.left_inv hi]; exact hj⟩
  apply DifferentiableOn.analyticOnNhd (f := g ∘ e.symm) _ ho _ hu
  intro z hz
  have hd := Common.overlap_hol (A.localChart r) a.val c hn (A.localChart t) b.val d
    A.continuous (A.compatible r t) a.property b.property (fun _ : Coord 0 => s)
    (w := ((0:Coord 0),z)) continuousAt_const (differentiableAt_const _) hz.1 hz.2
  exact (hd.comp (f := fun w : ℂ => ((0:Coord 0),w)) _
    ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt

/-- The centered chart at each point is the chart used for the
differential moduli space of the given curve family. -/
abbrev charts : ChartedSpace ℂ (CurveFiber f s) where
  atlas := range (Common.chart (curveCoordinates A) hn s)
  chartAt x := Common.chart (curveCoordinates A) hn s x.val
  mem_chart_source := Common.chart_mem _ _ s
  chart_mem_atlas x := ⟨x.val,rfl⟩

abbrev sliceAt (y : Y) : ↥(A.localChart (f y)).charts :=
  ⟨((curveCoordinates A).atPoint y).val,((curveCoordinates A).atPoint y).property.1⟩

theorem atlas :
    let _ := charts A hn s
    ComplexAtlas (CurveFiber f s) := by
  intro _ i j x hi hj
  exact disc_hol A hn s (f i.val) (f j.val) (sliceAt A i.val) (sliceAt A j.val)
    (Common.center (curveCoordinates A) i.val) (Common.center (curveCoordinates A) j.val) x hi hj

def V (i : ↥(A.localChart s).charts) : Set (CurveFiber f s) :=
  Subtype.val ⁻¹' active (A.localChart s) i.val

theorem open_V (i : ↥(A.localChart s).charts) : IsOpen (V A s i) :=
  (active_open (A.localChart s) i.val A.continuous).preimage continuous_subtype_val

theorem cover_V (x : CurveFiber f s) : ∃ i, x ∈ V A s i := by
  let P := A.localChart s
  have hx : f x.val ∈ P.e.source := x.property.symm ▸ P.mem
  obtain ⟨a,ha,hm⟩ := P.cover (P.e (f x.val)) (P.j x.val) ⟨x.val,hx,rfl,rfl⟩
  exact ⟨⟨a,ha⟩,hx,hm⟩

/-- Relative charts over the actual base coordinate centered at s. -/
def relative :
    let _ := charts A hn s
    RelativeCover (V A s) (Base (A.baseDimension s)) Y :=
  let _ := charts A hn s
  { p := (A.localChart s).e ∘ f
    m := Subtype.val
    e := fun i => Common.disc (A.localChart s) i.val 0 hn A.continuous s
    E := fun i => total (A.localChart s) i.val A.continuous
    mem := fun _ _ hx => hx
    center := by
      intro i x _
      apply Prod.ext
      · change (A.localChart s).e (f x.val) = 0
        rw [x.property,(A.localChart s).center]
      · exact (sub_zero _).symm
    fst := fun _ _ _ => rfl
    hol := by
      intro i j x hi hj
      have h := total_hol A s i j (y := x.val) hi hj
      have he : total (A.localChart s) i.val A.continuous x.val =
          (0,Common.disc (A.localChart s) i.val 0 hn A.continuous s x) := by
        apply Prod.ext
        · change (A.localChart s).e (f x.val) = 0
          rw [x.property,(A.localChart s).center]
        · exact (sub_zero _).symm
      rw [← he]
      exact h
    adapted := by
      intro i x hi
      let j := sliceAt A x.val
      let c := Common.center (curveCoordinates A) x.val
      have hj := Common.chart_mem (curveCoordinates A) hn s x
      exact ⟨hi,disc_hol A hn s s _ i j 0 c x hi hj,disc_hol A hn s _ s j i c 0 x hj hi⟩ }

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
open SurfaceMarking.MarkedSeparation DiskMotion

/-- Central coordinates remain adapted after a biholomorphic identification
of a model curve with the central fiber. -/
theorem adapted_relabel {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    (q : X ≃ₜ Z) (hq : HolomorphicMap q) (hr : HolomorphicMap q.symm)
    {e : OpenPartialHomeomorph Z ℂ} {x : X} (he : Adapted e (q x)) :
    Adapted (q.transOpenPartialHomeomorph e) x := by
  let a := chartAt ℂ x
  have ha : Adapted a x := by
    have h : AnalyticAt ℂ (a ∘ a.symm) (a x) := by
      apply (analyticAt_id (𝕜 := ℂ)).congr
      filter_upwards [a.open_target.mem_nhds (a.map_source (mem_chart_source ℂ x))] with z hz
      exact (a.right_inv hz).symm
    exact ⟨mem_chart_source ℂ x,h,h⟩
  have h' : Adapted a (q.symm (q x)) := by rwa [q.symm_apply_apply]
  exact ⟨he.1,(adapted_iff (f := q.symm) he h').mpr (hr _),
    (adapted_iff (f := q) ha he).mpr (hq _)⟩

def relabel {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {I B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {O : I → Set Z} (L : RelativeCover O B Y)
    (q : X ≃ₜ Z) (hq : HolomorphicMap q) (hr : HolomorphicMap q.symm) :
    RelativeCover (fun i => q ⁻¹' O i) B Y where
  p := L.p
  m := L.m ∘ q
  e i := q.transOpenPartialHomeomorph (L.e i)
  E := L.E
  mem i x hx := L.mem i (q x) hx
  center i x hx := L.center i (q x) hx
  fst := L.fst
  hol i j x hi hj := L.hol i j (q x) hi hj
  adapted i x hx := adapted_relabel q hq hr (L.adapted i (q x) hx)

variable {ι κ : Type} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
  {D : CurveDisks X ι} {M : Cover D B κ}

/-- For a given smoothly marked projective family, the prescribed biholomorphic
identification with the middle fiber determines the common central charts.
The source projection and the middle-fiber inclusion are unchanged. -/
theorem projective_trial [CompactSpace X] [T2Space X] (E : M.Embeddings)
    (q : X ≃ₜ CurveFiber f s) :
    let _ := charts A hn s
    HolomorphicMap q → HolomorphicMap q.symm →
    ∃ n, ∃ F : DiskRefinement D M.index M.U (fun i => q ⁻¹' V A s i) (Fin n),
      ∃ L : DiskFamily F.disks (Base (A.baseDimension s)) Y,
        L.p = (A.localChart s).e ∘ f ∧ L.m = (fun x => (q x).val) ∧
          F.disks.tangentAtlas.Trial L.trans ∧
          F.disks.tangentAtlas.Model (fun i j => (F.targetFamily E).trans j i) := by
  intro _ hq hr
  obtain ⟨n,F,h₁,h₂⟩ := DiskRefinement.simultaneous E (relabel (relative A hn s) q hq hr)
    (fun i => (open_V A s i).preimage q.continuous) (fun x => cover_V A s (q x))
  exact ⟨n,F,F.sourceFamily (relabel (relative A hn s) q hq hr),rfl,rfl,h₁,h₂⟩

omit [TopologicalSpace Y] [TopologicalSpace S] in
/-- The supplied trivialization gives the nonempty fibers used to define
the conventional chart inverses away from their targets. -/
theorem fibers_nonempty {Surface : Type*} [Nonempty Surface]
    (F : S × Surface → Y) (hF : ∀ t z, f (F (t,z)) = t) : ∀ t, Nonempty (CurveFiber f t) :=
  fun t => ⟨⟨F (t,Classical.arbitrary Surface),hF _ _⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DiskParametrix.Projective
end
