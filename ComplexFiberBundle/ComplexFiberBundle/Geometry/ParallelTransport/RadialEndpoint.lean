import ComplexFiberBundle.Geometry.ParallelTransport.RadialConnectionField

/-! Endpoint, inverse and joint holomorphic dependence for complete connections. -/

open TopologicalSpace Set Filter Metric
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.HolomorphicConnections.Definition310
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplexFiberBundle.Geometry.ParallelTransport.Radial

set_option maxHeartbeats 2400000

universe u v w

open CoverDolbeault SplittingCochains
open NzLean.HolomorphicConnections.RealBundleTransport
variable {X S E B V ι : Type u}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  {f : X → S} {U : OpenCover X ι}
  (P : AdaptedFibration E B V f U)
  (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)

/-- Individual horizontal lifts on the full time interval, with no
prescribed dependence on either the path or the initial condition. -/
def Complete : Prop :=
  ∀ γ : BasePath B S, ∀ x : {x : X // f x = γ.curve 0},
    ∃ c : TotalPath P, LiftsFrom P A γ x c

variable {o : S} (C : Patch B o)

/-- Chosen solutions are extended by the constant path outside the
ball to keep all the subsequent formulas free of dependent casts. -/
structure Travel where
  curve : S → X → ℝ → X
  solves (b : S) (x : X) (ha : f x ∈ C.domain) (hb : b ∈ C.domain) :
    ∃ c : TotalPath P, curve b x = c.curve ∧ c.curve 0 = x ∧
      IsHorizontalLift P A (C.path ha hb) c

theorem travelExists (hc : Complete P A) : Nonempty (Travel P A C) := by
  classical
  have sol (b : S) (x : X) (h : f x ∈ C.domain ∧ b ∈ C.domain) :
      ∃ c : TotalPath P, c.curve 0 = x ∧ IsHorizontalLift P A (C.path h.1 h.2) c :=
    hc _ ⟨x,(C.arc_zero h.1 b).symm⟩
  refine ⟨⟨fun b x => if h : f x ∈ C.domain ∧ b ∈ C.domain then
    (sol b x h).choose.curve else fun _ => x,?_⟩⟩
  intro b x ha hb
  exact ⟨_,dite_eq_left ⟨ha,hb⟩,(sol b x ⟨ha,hb⟩).choose_spec⟩

variable {P A C}

namespace Travel

variable (T : Travel P A C) {b : S} {x : X}

def endAt (b : S) (x : X) : X := T.curve b x 1

theorem projects (ha : f x ∈ C.domain) (hb : b ∈ C.domain) :
    f (T.endAt b x) = b := by
  obtain ⟨c,he,_,h⟩ := T.solves b x ha hb
  unfold endAt
  rw [he,(h 1 ⟨zero_le_one,le_rfl⟩).1]
  exact C.arc_one _ hb

theorem byTransport (ha : f x ∈ C.domain) (hb : b ∈ C.domain)
    (sol : ∃ c : TotalPath P,
      LiftsFrom P A (C.path ha hb) ⟨x,(C.arc_zero ha b).symm⟩ c) :
    T.endAt b x =
      (parallelTransportAt P A (C.path ha hb) ⟨x,(C.arc_zero ha b).symm⟩ sol).val := by
  obtain ⟨c,he,hc,h⟩ := T.solves b x ha hb
  unfold endAt
  rw [he]
  exact (parallelTransportAt_eq P A _ _ sol c ⟨hc,h⟩).symm

theorem roundTrip (ha : f x ∈ C.domain) (hb : b ∈ C.domain) :
    T.endAt (f x) (T.endAt b x) = x := by
  let y := T.endAt b x
  have hy : f y = b := T.projects ha hb
  obtain ⟨d,ed,hd,hd'⟩ := T.solves (f x) y (hy.symm ▸ hb) ha
  have hd'' : IsHorizontalLift P A (C.path hb ha) d := by
    have eqb : C.path (show f y ∈ C.domain from hy.symm ▸ hb) ha = C.path hb ha := by
      have aux {u v : S} (hu : u ∈ C.domain) (hv : v ∈ C.domain) (e : u = v) :
          C.path hu ha = C.path hv ha := by subst v; rfl
      exact aux _ _ hy
    rwa [← eqb]
  obtain ⟨c,ec,cs,hc⟩ := T.solves b x ha hb
  have init : (reversed P c).curve 0 = y := by
    change c.curve (1 - 0) = T.curve b x 1
    rw [ec,sub_zero]
  have same := lift_unique P A (C.path hb ha)
    ⟨y,hy.trans (C.arc_zero hb _).symm⟩ d (reversed P c) ⟨hd,hd''⟩
    ⟨init,reversedHorizontal P A C ha hb c hc⟩
  change T.curve (f x) y 1 = x
  rw [ed,same (show (1 : ℝ) ∈ timeInterval from ⟨zero_le_one,le_rfl⟩)]
  change c.curve (1 - 1) = x
  rw [sub_self,cs]

/-- Joint holomorphic dependence on the terminal point and the
initial point along any family of segments in one coordinate ball. -/
theorem endpointHolomorphic (H : Holomorphic P A)
    {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace G Y]
    {a : Y} {b : Y → S} {z : Y → X}
    (hb : b a ∈ C.domain) (hz : f (z a) ∈ C.domain)
    (db : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,B) b a)
    (dz : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) z a) :
    MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,E) (fun y => T.endAt (b y) (z y)) a := by
  let u := chartAt B o
  let dir (y : Y) := Patch.slope B o (f (z y)) (b y)
  let c (y : Y) (t : ℝ) := (dir y,T.curve (b y) (z y) t)
  have d₀ := (P.atlas.holomorphic (z a)).comp a dz
  have front : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,B) (fun y => u (b y)) a :=
    ((mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt hb.1).comp a db
  have back : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,B) (fun y => u (f (z y))) a :=
    ((mdifferentiable_chart (I := 𝓘(ℂ,B)) o).mdifferentiableAt hz.1).comp a d₀
  have dd : MDifferentiableAt 𝓘(ℂ,G) 𝓘(ℂ,B) dir a := front.sub back
  have near : ∀ᶠ y in 𝓝 a, f (z y) ∈ C.domain ∧ b y ∈ C.domain :=
    (d₀.continuousAt.eventually (C.isOpen.eventually_mem hz)).and
      (db.continuousAt.eventually (C.isOpen.eventually_mem hb))
  have cont : ∀ᶠ y in 𝓝 a, ContinuousOn (c y) timeInterval := by
    filter_upwards [near] with y hy
    obtain ⟨l,he,_,_⟩ := T.solves (b y) (z y) hy.1 hy.2
    unfold c
    rw [he]
    exact continuousOn_const.prodMk l.continuous
  have initial : MDifferentiableAt 𝓘(ℂ,G) (𝓘(ℂ,B).prod 𝓘(ℂ,E))
      (fun y => c y 0) a := by
    apply (dd.prodMk dz).congr_of_eventuallyEq
    filter_upwards [near] with y hy
    obtain ⟨l,he,hl,_⟩ := T.solves (b y) (z y) hy.1 hy.2
    unfold c
    rw [he,hl]
  have good : ∀ t ∈ timeInterval, MDifferentiableAt 𝓘(ℂ,G) (𝓘(ℂ,B).prod 𝓘(ℂ,E))
      (fun y => c y t) a := by
    let : ChartedSpace (B × E) (B × X) := prodChartedSpace B B E X
    refine continueHolomorphic (Z := B × X) (M := B × E) (B × B × V) (𝓘(ℂ,B).prod 𝓘(ℂ,E)) G c a cont ?_
      (show (0 : ℝ) ∈ timeInterval from ⟨le_rfl,zero_le_one⟩) initial
    intro p hp
    obtain ⟨i,hi⟩ := U.covers (c a p).2
    refine ⟨frame P o i,field P o A i,?_,frameD P o i,frameInvD P o H.inv i,
      fieldD P o A H i,?_⟩
    · apply (inFrame P o i _).mpr
      refine ⟨by rw [P.atlas.source]; exact hi,?_⟩
      obtain ⟨l,he,_,hl⟩ := T.solves (b a) (z a) hz hb
      change f (T.curve (b a) (z a) p) ∈ u.source
      rw [he,(hl _ hp).1]
      exact (C.arcInside hz hb hp).1
    · filter_upwards [near] with y hy
      obtain ⟨l,he,_,hl⟩ := T.solves (b y) (z y) hy.1 hy.2
      unfold c
      rw [he]
      exact equation P o A C hy.1 hy.2 l hl i
  exact (good 1 ⟨zero_le_one,le_rfl⟩).snd

end Travel

end ComplexFiberBundle.Geometry.ParallelTransport.Radial
end
