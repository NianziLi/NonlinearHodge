import ComplexFiberBundle.Geometry.HodgeVariation.SmoothPrincipalCoordinates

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

def curveTransition (t₀ : T.Pts) (c : T.Pts → α → OpenPartialHomeomorph S ℂ)
    (i j : α) (p : Coord T.dim × ℂ) : ℂ :=
  c (ret t₀ p.1) j ((c (ret t₀ p.1) i).symm p.2)

def CurveHol (T : Parameter) (c : T.Pts → α → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ t₀ t i j x, x ∈ (c t i).source → x ∈ (c t j).source →
    DifferentiableAt ℂ (curveTransition t₀ c i j) (t.val,c t i x)

namespace FrameSelection

variable (X : FrameSelection T A D H c fr t₀)

abbrev ModelPoint (T : Parameter) (Z : Type*) := Coord T.dim × ℂ × Z

/-- Simultaneous coordinate identities, including the actual point of
the marked bundle. They make no reference to the auxiliary real patch. -/
structure Reads (i : S) (k : η) (q : ModelPoint T Z) (p : V t₀) : Prop where
  region : q.1 ∈ T.region
  near : ret t₀ q.1 ∈ X.Y.R.N
  target : q.2.2 ∈ (H.c k).target
  source : (A t₀).π p ∈ (c (ret t₀ q.1) (X.J i)).source
  coord : q.2.1 = c (ret t₀ q.1) (X.J i) ((A t₀).π p)
  frame : (q.2.1,ret t₀ q.1) ∈ fr.domain (X.J i) (X.z i)
  value : X.Y.R.f (ret t₀ q.1) near p = (A (ret t₀ q.1)).R ((H.c k).symm q.2.2)
    (fr.lift (X.J i) (X.z i) (ret t₀ q.1) q.2.1)

theorem reads (hg : ComplexSemisimple H e) {r i : S} {l : ι} {k : η} {p : Coord T.dim × E}
    (hp : p ∈ (X.chart hg r i l k).source) :
    X.Reads i k (X.chart hg r i l k p) (((A t₀).c l).symm p.2) := by
  obtain ⟨_,h₁,hk,t,ht,he,hc,hz,hd,hv⟩ := X.coordinate hg r i l k p hp
  have hb : (X.chart hg r i l k p).1 = t.val := h₁.trans he.symm
  have hq : ret t₀ (X.chart hg r i l k p).1 = t := by rw [hb,ret_val]
  subst t
  exact ⟨by rw [hb]; exact Subtype.property _,ht,hk,hc,hz,hd,hv⟩

variable {X} {i j : S} {k m : η} {q q' : ModelPoint T Z} {p : V t₀} {g : G}

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem Reads.change (a : X.Reads i k q p) (b : X.Reads j m q' ((A t₀).R g p))
    (he : q'.1 = q.1) :
    (A t₀).π p ∈ (c (ret t₀ q.1) (X.J j)).source ∧
    q'.2.1 = curveTransition t₀ c (X.J i) (X.J j) (q.1,q.2.1) := by
  have hπ := ((A t₀).fibers p _).2 (show ∃ h, (A t₀).R h p = (A t₀).R g p from ⟨g,rfl⟩)
  have hs := b.source
  have hq := b.coord
  rw [he,← hπ] at hs hq
  refine ⟨hs,?_⟩
  dsimp only [curveTransition]
  rw [a.coord,(c _ _).left_inv a.source,hq]

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] in
theorem Reads.ratio (a : X.Reads i k q p) (b : X.Reads j m q' ((A t₀).R g p))
    (he : q'.1 = q.1) (w : G)
    (hw : fr.lift (X.J j) (X.z j) (ret t₀ q.1) q'.2.1 =
      (A (ret t₀ q.1)).R w (fr.lift (X.J i) (X.z i) (ret t₀ q.1) q.2.1)) :
    (H.c m).symm q'.2.2 = w⁻¹ * (H.c k).symm q.2.2 * g := by
  rcases q' with ⟨d,z,y⟩
  change d = q.1 at he
  subst d
  have h := b.value
  dsimp only at h hw ⊢
  let t := ret t₀ q.1
  have pr := X.Y.pr t
  rw [X.Y.R.equivariant,a.value,hw,pr.act,pr.act] at h
  have free {u v : G} {p : V t} (hs : (A t).R u p = (A t).R v p) : u = v := by
    apply mul_inv_eq_one.mp
    apply pr.free _ p
    rw [← pr.act,hs,pr.act,mul_inv_cancel,pr.unit]
  have hh := free h
  rw [mul_assoc,hh,inv_mul_cancel_left]

end FrameSelection

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
