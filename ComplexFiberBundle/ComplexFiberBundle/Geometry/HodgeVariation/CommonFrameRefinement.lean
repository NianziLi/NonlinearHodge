import ComplexFiberBundle.Geometry.HodgeVariation.PlotUniformTail
import ComplexFiberBundle.Geometry.HodgeVariation.FixedDiskCover
import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalFrameFunctions
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
variable {P E S G ι κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {H : Charts G Z η} {e : η} {A : Atlas P E S G ι}
    {j : CurveAtlas S κ}

theorem Refines.curveCompatible {δ α : Type*} {l : CurveAtlas S δ} {ρ : δ → κ}
    {D : Charts S (Fin 2 → ℝ) α} (R : Refines j l ρ)
    (h : FramedAtlas.CurveCompatible j D) : FramedAtlas.CurveCompatible l D := by
  intro i k x hi hk
  rw [R.eq i,R.inv i]
  exact h _ _ _ (R.source i hi) hk

theorem framed_of_domains {Q : Parameter}
    {r : Q.Pts → Subtype (stablePair A j.e H e F)}
    {f : Frames Q (fun _ => P) κ Z}
    (hf : familyIn (D := Q) (fun _ => A) (fun _ => j.e) H (fun t => (r t).val) f)
    {l : CurveAtlas S (κ × ℂ)} (R : Refines j l Prod.fst)
    (a t : Q.Pts) (hs : ∀ i : κ × ℂ, ∃ z, ∀ w ∈ (l.e i).target,
      (w,t) ∈ f.domain i.1 (z,a)) :
    Nonempty (FramedAtlas A l H (r t).val) := by
  choose b hb using hs
  let σ (i : κ × ℂ) := f.lift i.1 (b i,a) t
  let φ (i : κ × ℂ) := fun z => f.coeff i.1 (b i,a) (z,t)
  refine ⟨⟨σ,φ,?_,?_,?_⟩⟩
  · intro i z hz
    have h := frameGerm_of_family (r := r) hf (b i,a) t (k := i.1) (z := z) (hb i z hz)
    refine ⟨⟨hz,?_,h.1.2.2⟩,?_⟩
    · rw [R.inv i]
      exact h.1.2.1
    · rw [R.inv i]
      exact h.2
  · intro i z hz
    exact jointAt_slice (hf.2.1 i.1 (b i,a) (z,t) (hb i z hz)).2
  · intro i k x hi hk
    have hm : meets (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (l.e i x,t) := by
      change (j.e i.1).symm (l.e i x) ∈ (j.e k.1).source
      rw [R.eq i,(j.e i.1).left_inv (R.source i hi)]
      exact R.source k hk
    have hd : transition (D := Q) (X := fun _ => S) (fun _ => j.e) i.1 k.1
        (l.e i x,t) ∈ f.domain k.1 (b k,a) := by
      change (j.e k.1 ((j.e i.1).symm (l.e i x)),t) ∈ _
      rw [R.eq i,(j.e i.1).left_inv (R.source i hi),← R.eq k]
      exact hb k _ ((l.e k).map_source hk)
    obtain ⟨g,hg,he⟩ := hf.2.2 i.1 (b i,a) k.1 (b k,a) (l.e i x,t)
      (hb i _ ((l.e i).map_source hi)) hm hd
    have hc : ContinuousAt (fun z : ℂ => (z,t)) (l.e i x) :=
      continuousAt_id.prodMk continuousAt_const
    refine ⟨_,jointGroupAt_slice hg,?_⟩
    rw [R.eq k,R.inv i]
    exact hc.eventually he

/-- A single finite-scale refinement works throughout a neighborhood
in the given geometric quotient chart. This does not require a lift
of the chart or a joint choice of representatives. -/
theorem local_framed_refinement [CompactSpace S]
    (O : GeometricChart (fixed F A j.e H e)) (a : O.D.Pts) :
    ∃ l : CurveAtlas S (κ × ℂ), Refines j l Prod.fst ∧
      ∀ᶠ t in 𝓝 a, ∃ r : Subtype (stablePair A j.e H e F),
        Quot.mk _ r = (O.c t).val ∧ Nonempty (FramedAtlas A l H r.val) := by
  obtain ⟨l,R,h⟩ := fixed_disk_refinements j
  let B (n : ℕ) (w : Fiber F A j.e H e) :=
    ∃ r : Subtype (stablePair A j.e H e F),
      Quot.mk _ r = w.val ∧ Nonempty (FramedAtlas A (l n) H r.val)
  have hb (Q : Parameter) (q : Q.Pts → Fiber F A j.e H e)
      (hq : fixed F A j.e H e Q q) (s : Q.Pts) :
      ∀ᶠ p : ℕ × Q.Pts in atTop ×ˢ 𝓝 s, B p.1 (q p.2) := by
    obtain ⟨r,hr,f,hf⟩ := hq
    have he := h Q.Pts s (fun i z => f.domain i (z,s))
      (fun i z => (hf.1 i (z,s)).1) (fun i z => (hf.1 i (z,s)).2)
    filter_upwards [he] with p hp
    exact ⟨r p.2,hr p.2,framed_of_domains (r := r) (j := j) hf (R p.1) s p.2 hp⟩
  have h0 : ∀ᶠ n in atTop, B n (O.c a) :=
    ((tendsto_id : Tendsto id (atTop : Filter ℕ) atTop).prodMk
      (tendsto_const_nhds (x := a))).eventually
        (hb O.D (fun _ => O.c a) (fixed_const F A j.e H e O.D (O.c a)) a)
  obtain ⟨n,hn⟩ := plot_uniform_tail O a B h0 hb
  exact ⟨l n,R n,hn⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
