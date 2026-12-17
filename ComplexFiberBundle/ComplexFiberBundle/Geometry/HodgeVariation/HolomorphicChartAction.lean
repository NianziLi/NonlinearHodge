import ComplexFiberBundle.Geometry.HodgeVariation.ComplexFrameChanges
import ComplexFiberBundle.Geometry.HodgeVariation.FrameReading
import ComplexFiberBundle.Geometry.HodgeVariation.HolomorphicFramePatch

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

namespace FrameSelection
variable {X : FrameSelection T A D H c fr t₀} {i j : S} {k m : η}

/-- A change of product coordinates, possibly followed by a right action. -/
def Align (X : FrameSelection T A D H c fr t₀) (i j : S) (k m : η)
    (q r : ModelPoint T Z) (g : G) : Prop :=
  r.1 = q.1 ∧ ∃ p, X.Reads i k q p ∧ X.Reads j m r ((A t₀).R g p)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem Align.curve {q r : ModelPoint T Z} {g : G} (ha : X.Align i j k m q r g) :
    r.2.1 = curveTransition t₀ c (X.J i) (X.J j) (q.1,q.2.1) := by
  obtain ⟨h,p,a,b⟩ := ha
  exact (a.change b h).2

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

omit [FiniteDimensional ℂ Z] in
/-- In holomorphic coordinates the second frame equals the first
multiplied by u(b,z); thus y ↦ u(b,z)⁻¹ y g is the group coordinate
of the point in the second frame, after right translation by g. -/
theorem align_hol (hg : ComplexSemisimple H e)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hs : CurveHol T c) {q r : Y → ModelPoint T Z} {g : Y → G} {x : Y}
    (hq : DifferentiableAt ℂ q x) (hG : GroupHolAt H g x)
    (ha : ∀ᶠ y in 𝓝 x, X.Align i j k m (q y) (r y) (g y)) :
    DifferentiableAt ℂ r x := by
  let v := fun y => ((q y).1,(q y).2.1)
  let l := fun y => ((q y).2.1,ret t₀ (q y).1)
  have hv : DifferentiableAt ℂ v x := hq.fst.prodMk hq.snd.fst
  obtain ⟨he,p,a,b⟩ := ha.self_of_nhds
  obtain ⟨hjs,hr⟩ := a.change b he
  have hv' : v x = ((ret t₀ (q x).1).val,c (ret t₀ (q x).1) (X.J i) ((A t₀).π p)) :=
    Prod.ext (val_ret t₀ a.region).symm a.coord
  have hχ : DifferentiableAt ℂ (curveTransition t₀ c (X.J i) (X.J j)) (v x) := by
    rw [hv']
    exact hs t₀ _ _ _ _ a.source hjs
  have hd : DifferentiableAt ℂ (fun y => (r y).2.1) x :=
    (hχ.comp x hv).congr_of_eventuallyEq (ha.mono fun _ h => h.curve)
  have h0 : DifferentiableAt ℂ (fun y => (r y).1) x :=
    hq.fst.congr_of_eventuallyEq (ha.mono fun _ h => h.1)
  have hm : Marked.meets (D := T) (X := fun _ => S) c (X.J i) (X.J j) (l x) := by
    change (c (ret t₀ (q x).1) (X.J i)).symm (q x).2.1 ∈ _
    rw [a.coord,(c _ _).left_inv a.source]
    exact hjs
  have hdom : Marked.transition (D := T) (X := fun _ => S)
      c (X.J i) (X.J j) (l x) ∈ fr.domain (X.J j) (X.z j) := by
    have ht := b.frame
    rw [he,hr] at ht
    exact ht
  obtain ⟨w,hw,hw'⟩ := hf.2.2 (X.J i) (X.z i) (X.J j) (X.z j) (l x) a.frame hm hdom
  have hu : GroupHolAt H (w ∘ l) x :=
    (ambient_group_hol T t₀ X.Y.parameter (p := v x) a.region hw).precomp hv
  have hl : ContinuousAt l x := (ambient_frame T t₀ X.Y.parameter (p := v x)
    a.region).comp (f := v) hv.continuousAt
  let R := fun y => (H.c m).symm (r y).2.2
  have hR : GroupHolAt H R x := by
    have h := groupHol_chart hg hq.snd.snd a.target
    apply (GroupHolAt.mul hg (GroupHolAt.mul hg (GroupHolAt.inv hg hu) h) hG).congr
    filter_upwards [ha,hl.eventually hw'] with y hy hy'
    obtain ⟨h₁,p',a',b'⟩ := hy
    apply a'.ratio b' h₁ (w (l y))
    rw [(a'.change b' h₁).2]
    exact hy'
  have hy : R x ∈ (H.c m).source := (H.c m).map_target b.target
  have h₂ : DifferentiableAt ℂ (fun y => (r y).2.2) x := by
    apply (hR.2 m hy).congr_of_eventuallyEq
    filter_upwards [ha] with y hy'
    obtain ⟨_,_,_,b'⟩ := hy'
    exact ((H.c m).right_inv b'.target).symm
  exact h0.prodMk (hd.prodMk h₂)

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [IsTopologicalGroup G] [FiniteDimensional ℂ Z]
open Marked

namespace FrameSelection
variable {X : FrameSelection T A D H c fr t₀} {i j : S} {k m : η}

variable (X : FrameSelection T A D H c fr t₀) (hg : ComplexSemisimple H e)
  {r s : S} {l n : ι}





/-- On any smooth or holomorphic test domain the chart identity is a
local identity, including the neighborhood needed for differentiation. -/
theorem align_germ {Y : Type*} [TopologicalSpace Y] {x : Y} {q : Y → ModelPoint T Z}
    {f : Y → Coord T.dim × E} {g : Y → G}
    (hq : ContinuousAt q x) (hf : ContinuousAt f x)
    (hc : q x ∈ (X.chart hg r i l k).target) (hd : f x ∈ (X.chart hg s j n m).source)
    (he : ∀ᶠ y in 𝓝 x, (f y).1 = ((X.chart hg r i l k).symm (q y)).1 ∧
      (((A t₀)).c n).symm (f y).2 = (A t₀).R (g y) ((((A t₀)).c l).symm ((X.chart hg r i l k).symm (q y)).2)) :
    ∀ᶠ y in 𝓝 x, X.Align i j k m (q y) ((X.chart hg s j n m) (f y)) (g y) := by
  filter_upwards [hq.eventually ((X.chart hg r i l k).open_target.eventually_mem hc),
    hf.eventually ((X.chart hg s j n m).open_source.eventually_mem hd),he] with y a b h
  have h₁ := X.reads hg (r := r) (i := i) (l := l) (k := k) ((X.chart hg r i l k).map_target a)
  rw [(X.chart hg r i l k).right_inv a] at h₁
  have h₂ := X.reads hg (r := s) (i := j) (l := n) (k := m) b
  rw [h.2] at h₂
  have ha : ((X.chart hg r i l k).symm (q y)).1 = (q y).1 := congrArg Prod.fst ((X.chart hg r i l k).right_inv a)
  exact ⟨h.1.trans ha,_,h₁,h₂⟩

theorem action_hol
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hs : CurveHol T c) {b : Coord T.dim} {p : V t₀} {g : G} {a : η}
    (hi : p ∈ ((A t₀).c l).source) (ha : g ∈ (H.c a).source)
    (hj : (A t₀).R g p ∈ ((A t₀).c n).source)
    (hc : (b,(A t₀).c l p) ∈ (X.chart hg r i l k).source)
    (hd : (b,(A t₀).c n ((A t₀).R g p)) ∈ (X.chart hg s j n m).source) :
    Raw.JointAction (A t₀) H (X.patch hg hf r i l k) (X.patch hg hf s j n m)
      l n a (b,(A t₀).c l p) g := by
  let x := ((X.chart hg r i l k) (b,(A t₀).c l p),H.c a g)
  let y := fun q : ModelPoint T Z × Z => (X.chart hg r i l k).symm q.1
  have cy : ContinuousAt y x := ((X.chart hg r i l k).symm.continuousAt ((X.chart hg r i l k).map_source hc)).comp
    (f := Prod.fst) (x := x) continuousAt_fst
  have ey : y x = (b,(A t₀).c l p) := (X.chart hg r i l k).left_inv hc
  let z := fun q : ModelPoint T Z × Z => (H.c a).symm q.2
  have cz : GroupHolAt H z x := groupHol_chart hg differentiableAt_snd ((H.c a).map_source ha)
  let w := fun q => ((A t₀).c l).symm (y q).2
  have cw : ContinuousAt w x := (((A t₀).c l).symm.continuousAt
    (by rw [ey]; exact ((A t₀).c l).map_source hi : (y x).2 ∈ ((A t₀).c l).target)).comp
      (f := fun q => (y q).2) (x := x) cy.snd
  let u' := fun q => (A t₀).R (z q) (w q)
  have cu : ContinuousAt u' x := (X.Y.pr t₀).joint.continuousAt.comp (cz.1.prodMk_nhds cw)
  have eu : u' x = (A t₀).R g p := by
    have ez : z x = g := (H.c a).left_inv ha
    simp only [u',w,ey,ez,((A t₀).c l).left_inv hi]
  have hu : u' x ∈ ((A t₀).c n).source := eu.symm ▸ hj
  let f := fun q => ((y q).1,(A t₀).c n (u' q))
  have cf : ContinuousAt f x := cy.fst.prodMk_nhds ((((A t₀).c n).continuousAt hu).comp cu)
  have ef : f x ∈ (X.chart hg s j n m).source := by
    dsimp only [f]
    rw [ey,eu]
    exact hd
  have hh := X.align_germ hg (q := Prod.fst) (x := x) (g := z)
    continuousAt_fst cf (show x.1 ∈ (X.chart hg r i l k).target from (X.chart hg r i l k).map_source hc) ef
    (by
      filter_upwards [cu.eventually (((A t₀).c n).open_source.eventually_mem hu)] with q hq
      exact ⟨rfl,((A t₀).c n).left_inv hq⟩)
  exact align_hol hg hf hs differentiableAt_fst cz hh

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
