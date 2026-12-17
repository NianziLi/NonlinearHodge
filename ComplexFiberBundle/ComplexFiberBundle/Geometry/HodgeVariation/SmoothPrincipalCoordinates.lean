import ComplexFiberBundle.Geometry.HodgeVariation.MarkedProductCharts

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

/-- Each relative complex coordinate is also a smooth coordinate on
the marked product. This records the smoothness of its inverse as well. -/
def Realizes (L : α → Curve (Coord T.dim) D)
    (c : T.Pts → α → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ i t x, x ∈ (c t i).source →
    (t.val,x) ∈ (L i).c.source ∧ (L i).c (t.val,x) = (t.val,c t i x)

/-- The chosen family sections and their domains are the very ones
appearing in the classifying family. -/
structure FrameSelection (T : Parameter) {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    (A : ∀ t, Atlas (V t) E S G ι) (D : Charts S (Fin 2 → ℝ) κ)
    (H : Charts G Z η) (c : T.Pts → α → OpenPartialHomeomorph S ℂ)
    (fr : Marked.Frames T V α Z) (t₀ : T.Pts) where
  Y : Framed T A D H t₀
  J : S → α
  z : S → Marked.Loc T
  same : ∀ i, Y.σ i = actualFrame (T := T) c fr J z i
  data : ∀ i p, p ∈ Y.F.U i →
    p.1 ∈ (c p.2 (J i)).source ∧
    (c p.2 (J i) p.1,p.2) ∈ fr.domain (J i) (z i) ∧
    (Y.L i).c (p.2.val,p.1) = (p.2.val,c p.2 (J i) p.1)

theorem select (h : ∀ t, Principal (A t) D H)
    (hT : IsOpen T.region) (L : α → Curve (Coord T.dim) D)
    (hl : Realizes (T := T) L c)
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H u fr)
    (hs : HasSmoothProduct h c fr t₀) :
    Nonempty (FrameSelection T A D H c fr t₀) := by
  obtain ⟨B,J,z,R,_,hb,_⟩ := hs
  let σ := actualFrame (T := T) c fr J z
  have hσ (i : S) (p : S × T.Pts) (hi : p ∈ B.U i) :
      (A p.2).π (σ i p) = p.1 ∧ B.frame i p = (patch (h p.2) p.1).ρ (σ i p) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hb i p hi
    exact ⟨(hf.2.1 (J i) (z i) _ h₂).1.2.1.trans ((c p.2 (J i)).left_inv h₁),h₃⟩
  let Y : Framed T A D H t₀ := ⟨hT,h,B,σ,hσ,R,fun i => L (J i),
    fun i p hi => (hl (J i) p.2 p.1 (hb i p hi).1).1⟩
  exact ⟨Y,J,z,fun _ => rfl,fun i p hi =>
    ⟨(hb i p hi).1,(hb i p hi).2.1,(hl (J i) p.2 p.1 (hb i p hi).1).2⟩⟩

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

namespace FrameSelection

variable (X : FrameSelection T A D H c fr t₀) (hg : ComplexSemisimple H e)

def chart (r i : S) (l : ι) (k : η) : OpenPartialHomeomorph
    (Coord T.dim × E) (Coord T.dim × ℂ × Z) :=
  (X.Y.box hg r i l k).chart (X.Y.pr t₀)

theorem coordinate (r i : S) (l : ι) (k : η) (p : Coord T.dim × E)
    (hp : p ∈ (X.chart hg r i l k).source) :
    let a := ((A t₀).c l).symm p.2
    let x := (A t₀).π a
    let q := X.chart hg r i l k p
    p ∈ X.Y.U ×ˢ ((A t₀).c l).target ∧ q.1 = p.1 ∧
      q.2.2 ∈ (H.c k).target ∧ ∃ t : T.Pts, ∃ ht : t ∈ X.Y.R.N,
        t.val = p.1 ∧ x ∈ (c t (X.J i)).source ∧ q.2.1 = c t (X.J i) x ∧
        (q.2.1,t) ∈ fr.domain (X.J i) (X.z i) ∧
        X.Y.R.f t ht a = (A t).R ((H.c k).symm q.2.2)
          (fr.lift (X.J i) (X.z i) t q.2.1) := by
  intro a x q
  obtain ⟨hd,h₁,h₂,t,ht,he,hi,hf⟩ := X.Y.actual hg r i l k p hp
  have hk : q.2.2 ∈ (H.c k).target := ((X.chart hg r i l k).map_source hp).2.1
  obtain ⟨hc,hz,hl⟩ := X.data i (x,t) hi
  have hz' : q.2.1 = c t (X.J i) x := by
    change (X.Y.L i).c (t.val,x) = (t.val,c t (X.J i) x) at hl
    rw [he] at hl
    exact h₂.trans (congrArg Prod.snd hl)
  refine ⟨hd,h₁,hk,t,ht,he,hc,hz',?_,?_⟩
  · rw [hz']
    exact hz
  · rw [hz']
    rw [X.same i] at hf
    exact hf

/-- The third coordinate is the chart of the unique group element of
the prescribed classifying frame, on the whole source of each chart. -/
def RealCoordinates : Prop :=
  ∀ r i l k p, p ∈ (X.chart hg r i l k).source →
    let a := ((A t₀).c l).symm p.2
    let x := (A t₀).π a
    let q := X.chart hg r i l k p
    q.2.2 ∈ (H.c k).target ∧ ∃ t : T.Pts, ∃ ht : t ∈ X.Y.R.N,
      t.val = p.1 ∧ x ∈ (c t (X.J i)).source ∧ q.2.1 = c t (X.J i) x ∧
      (q.2.1,t) ∈ fr.domain (X.J i) (X.z i) ∧
      ∀ g, X.Y.R.f t ht a = (A t).R g (fr.lift (X.J i) (X.z i) t q.2.1) ↔
        g = (H.c k).symm q.2.2

theorem realCoordinates : X.RealCoordinates hg := by
  intro r i l k p hp a x q
  obtain ⟨_,_,hk,t,ht,hb,hc,hz,hd,he⟩ := X.coordinate hg r i l k p hp
  refine ⟨hk,t,ht,hb,hc,hz,hd,fun g => ?_⟩
  refine ⟨fun hv => ?_,fun h => by rw [h]; exact he⟩
  let s := fr.lift (X.J i) (X.z i) t q.2.1
  let v := (H.c k).symm q.2.2
  have h : (A t).R g s = (A t).R v s := hv.symm.trans he
  have hu := X.Y.pr t
  apply mul_inv_eq_one.mp
  apply hu.free _ s
  rw [← hu.act,h,hu.act,mul_inv_cancel,hu.unit]

/-- A genuine smooth atlas, with a separate family frame, auxiliary
principal patch and group chart allowed at each point. -/
def SmoothAtlas : Prop :=
  IsOpen X.Y.U ∧ t₀.val ∈ X.Y.U ∧
  (∀ l, ∀ p ∈ X.Y.U ×ˢ ((A t₀).c l).target, ∃ r i k, p ∈ (X.chart hg r i l k).source) ∧
  ∀ r i l k, let C := X.chart hg r i l k
    C.source ⊆ X.Y.U ×ˢ ((A t₀).c l).target ∧
    (∀ q ∈ C.source, (C q).1 = q.1) ∧
    ContDiffOn ℝ ∞ C C.source ∧ ContDiffOn ℝ ∞ C.symm C.target

theorem smoothAtlas : X.SmoothAtlas hg := by
  refine ⟨X.Y.open_U,X.Y.center_mem,X.Y.cover hg,?_⟩
  intro r i l k C
  let R := X.Y.box hg r i l k
  exact ⟨fun _ hp => (X.coordinate hg r i l k _ hp).1,fun _ _ => rfl,
    fun q hq => (R.toCoord_smooth hg (X.Y.pr t₀) q hq).contDiffWithinAt,
    fun q hq => (R.fromCoord_smooth hg q hq).contDiffWithinAt⟩

end FrameSelection

variable [T2Space S] [CompactSpace S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem classifyingSmoothCoordinates (hg : ComplexSemisimple H e)
    (h : ∀ t, Principal (A t) D H) (hT : IsOpen T.region)
    (hc : Marking T D c) (hs : ChartsJoint T D c)
    (L : α → Curve (Coord T.dim) D) (hl : Realizes (T := T) L c)
    {q : ∀ t, stableClasses (A t) (c t) H e F}
    (hq : Marked.represents (D := T) (X := fun _ => S) F A c H e q) :
    ∃ (v : ∀ t, Subtype (stablePair (A t) (c t) H e F)) (fr : Marked.Frames T V α Z),
      (∀ t, Quot.mk _ (v t) = q t) ∧
      Marked.familyIn (D := T) (X := fun _ => S) A c H (fun t => (v t).val) fr ∧
      ∀ t₀ : T.Pts, ∃ X : FrameSelection T A D H c fr t₀, X.SmoothAtlas hg ∧ X.RealCoordinates hg := by
  obtain ⟨v,f,hv,hf,hprod⟩ := smoothPrincipalProduct hg h hc hs hq
  refine ⟨v,f,hv,hf,fun t₀ => ?_⟩
  obtain ⟨X⟩ := select h hT L hl hf (hprod t₀)
  exact ⟨X,X.smoothAtlas hg,X.realCoordinates hg⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
