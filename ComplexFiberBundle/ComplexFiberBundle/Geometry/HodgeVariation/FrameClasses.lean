import ComplexFiberBundle.Geometry.HodgeVariation.ChartStability
import ComplexFiberBundle.Geometry.HodgeVariation.MoveCurveFrames

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D : Parameter} {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


variable {B : Type*} [TopologicalSpace B] {M : ComplexBase B}
    {X : B → Type*} [∀ b, TopologicalSpace (X b)]
    {κ μ : Type*}
    {c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ}
    {d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ}

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two relative atlases on the same family with jointly holomorphic
coordinate changes on their common domains. -/
structure Change (M : ComplexBase B)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
    (d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ) : Prop where
  left : RelativeCoordinates M c
  right : RelativeCoordinates M d
  cd : Along M c d
  dc : Along M d c

theorem compatible (hc : RelativeCoordinates M c) (hd : RelativeCoordinates M d)
    (h : RelativeCoordinates M (fun b => Sum.elim (c b) (d b))) :
    Change M c d :=
  ⟨hc,hd,(along_both hc.1 hd.1 h).1,(along_both hc.1 hd.1 h).2⟩

namespace Change
variable (h : Change M c d) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem symm (h : Change M c d) : Change M d c :=
  ⟨h.right,h.left,h.dc,h.cd⟩

section Point
variable {b : B} {P : Type*} [TopologicalSpace P]
    (A : Atlas P E (X b) G ι) (H : Charts G Z η) (e : η)

def pair (z : Subtype (stablePair A (c b) H e F)) :
    Subtype (stablePair A (d b) H e F) :=
  ⟨z.val,(stable_rechart A _ _ H e F z.val (h.left.1 b) (h.right.1 b)
    (h.cd.fixed b) (h.dc.fixed b)).mp z.property⟩

def classes : stableClasses A (c b) H e F ≃ stableClasses A (d b) H e F where
  toFun := Quot.lift (fun z => Quot.mk _ (h.pair F A H e z)) (fun _ _ hz => Quot.sound hz)
  invFun := Quot.lift (fun z => Quot.mk _ (h.symm.pair F A H e z)) (fun _ _ hz => Quot.sound hz)
  left_inv z := Quot.inductionOn z (fun _ => rfl)
  right_inv z := Quot.inductionOn z (fun _ => rfl)

end Point

theorem transport {p : D.Pts → B} (hp : M.plots D p)
    {V : D.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    (A : ∀ t, Atlas (V t) E (X (p t)) G ι) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (A t) (c (p t)) H e F)
    (hq : represents (D := D) F A (fun t => c (p t)) H e q) :
    represents (D := D) F A (fun t => d (p t)) H e
      (fun t => h.classes F (A t) H e (q t)) := by
  obtain ⟨z,hz,f,hf⟩ := hq
  refine ⟨fun t => h.pair F (A t) H e (z t),fun t => ?_,
    moveFrames h.dc p f,move_family h.dc hp h.right hf⟩
  exact congrArg (h.classes F (A t) H e) (hz t)

theorem represents_iff {p : D.Pts → B} (hp : M.plots D p)
    {V : D.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    (A : ∀ t, Atlas (V t) E (X (p t)) G ι) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (A t) (c (p t)) H e F) :
    represents (D := D) F A (fun t => c (p t)) H e q ↔
    represents (D := D) F A (fun t => d (p t)) H e
      (fun t => h.classes F (A t) H e (q t)) := by
  refine ⟨h.transport F hp A H e q,fun hq => ?_⟩
  have ht := h.symm.transport F hp A H e _ hq
  have eq : (fun t => h.symm.classes F (A t) H e (h.classes F (A t) H e (q t))) = q :=
    funext fun t => (h.classes F (A t) H e).symm_apply_apply _
  rw [eq] at ht
  exact ht

section Point
variable {b : B} {P : Type*} [TopologicalSpace P]
    (A : Atlas P E (X b) G ι) (H : Charts G Z η) (e : η)

def fiber : Fiber F A (c b) H e ≃ Fiber F A (d b) H e :=
  (h.classes F A H e).subtypeEquiv fun q =>
    h.represents_iff F (M.const (Parameter.affine 0) b) (fun _ => A) H e (fun _ => q)

theorem fixed_map (D : Parameter) (q : D.Pts → Fiber F A (c b) H e)
    (hq : fixed F A (c b) H e D q) :
    fixed F A (d b) H e D (fun t => h.fiber F A H e (q t)) :=
  h.transport F (M.const D b) (fun _ => A) H e (fun t => (q t).val) hq

theorem good (z : Fiber F A (c b) H e) :
    Good F A (c b) H e z ↔ Good F A (d b) H e (h.fiber F A H e z) := by
  rw [good_iff,good_iff]
  exact regularEquiv (h.fiber F A H e) (h.fixed_map F A H e)
    (h.symm.fixed_map F A H e) z

def goodFiber : GoodFiber F A (c b) H e ≃ GoodFiber F A (d b) H e :=
  (h.fiber F A H e).subtypeEquiv (h.good F A H e)

theorem good_map (D : Parameter) (q : D.Pts → GoodFiber F A (c b) H e)
    (hq : fiberPlots F A (c b) H e D q) :
    fiberPlots F A (d b) H e D (fun t => h.goodFiber F A H e (q t)) := by
  refine quotientHol_chart (fixed_stable F A (d b) H e) (h.fiber F A H e)
    (quotientHol_of_families _ (h.fixed_map F A H e))
    (q := fun t => (q t).val) hq ?_
  intro t
  exact (good_iff F A (d b) H e _).mp (h.goodFiber F A H e (q t)).property

end Point
end Change

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart
end
