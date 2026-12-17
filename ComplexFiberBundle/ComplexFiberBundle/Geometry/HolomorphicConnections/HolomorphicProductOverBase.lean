import ComplexFiberBundle.Geometry.HolomorphicConnections.NormalizedFamily

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {B E Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]

/- Li–Sheng, Proposition 2.24, final implication. The automorphisms
used to normalize a smooth family of fiber biholomorphisms must be
expressible in arbitrary source and target charts. This step supplies
that coordinate change. The construction of the family from radial
transport and the comparison of the connection models remain separate. -/

def correctionCoordinates (R : B × Y → Y) (a d : Y) (p : B × E) : E :=
  chartAt E d (R (p.1,(chartAt E a).symm p.2))

theorem correctionInCharts (A : ComplexAtlas E Y)
    {R : B × Y → Y} {s : B} (h : SliceMaps E R s)
    {y a d : Y} (ha : y ∈ (chartAt E a).source)
    (hd : R (s,y) ∈ (chartAt E d).source) :
    ContinuousAt R (s,y) ∧
    ContDiffAt ℝ ∞ (correctionCoordinates R a d) (s,chartAt E a y) ∧
    DifferentiableAt ℂ (fun w => correctionCoordinates R a d (s,w))
      (chartAt E a y) := by
  obtain ⟨c,hc,hc',cont,sm,hol⟩ := h y
  let z := chartAt E a y
  let J := fun p : B × E => (p.1,change a c p.2)
  let L := coordinates R c ∘ J
  have src : ContDiffAt ℂ ∞ (change a c) z := A a c y ha hc
  have ch : change a c z = chartAt E c y := by
    unfold change z
    rw [(chartAt E a).left_inv ha]
  have jval : J (s,z) = (s,chartAt E c y) := by
    simp only [J,ch]
  have jreg : ContDiffAt ℝ ∞ J (s,z) :=
    contDiffAt_fst.prodMk ((src.restrict_scalars ℝ).comp (s,z)
      (f := (Prod.snd : B × E → E)) contDiffAt_snd)
  have lreg : ContDiffAt ℝ ∞ L (s,z) := by
    have w : ContDiffAt ℝ ∞ (coordinates R c) (J (s,z)) := by
      rw [jval]
      exact sm
    exact w.comp (s,z) jreg
  have lval : L (s,z) = chartAt E c (R (s,y)) := by
    simp only [L,Function.comp_apply,jval,coordinates,(chartAt E c).left_inv hc]
  have tgt : ContDiffAt ℂ ∞ (change c d) (L (s,z)) := by
    rw [lval]
    exact A c d (R (s,y)) hc' hd
  have lhol : DifferentiableAt ℂ (fun w => L (s,w)) z := by
    have w : DifferentiableAt ℂ (fun v => coordinates R c (s,v)) (change a c z) := by
      rw [ch]
      exact hol
    exact w.comp z (src.differentiableAt (by simp))
  have lim : Tendsto (fun p : B × E => (chartAt E a).symm p.2)
      (𝓝 (s,z)) (𝓝 y) :=
    (back_limit E ha).comp continuousAt_snd.tendsto
  have limR : Tendsto (fun p : B × E => R (p.1,(chartAt E a).symm p.2))
      (𝓝 (s,z)) (𝓝 (R (s,y))) :=
    cont.tendsto.comp (continuousAt_fst.tendsto.prodMk_nhds lim)
  have eq : correctionCoordinates R a d =ᶠ[𝓝 (s,z)] change c d ∘ L := by
    filter_upwards [lim.eventually ((chartAt E c).open_source.eventually_mem hc),
      limR.eventually ((chartAt E c).open_source.eventually_mem hc')] with p hp hq
    simp only [correctionCoordinates,Function.comp_apply,L,J,coordinates,change,
      (chartAt E c).left_inv hp,(chartAt E c).left_inv hq]
  refine ⟨cont,((tgt.restrict_scalars ℝ).comp (s,z) lreg).congr_of_eventuallyEq eq,?_⟩
  have slice : ContinuousAt (fun w : E => (s,w)) z :=
    continuousAt_const.prodMk continuousAt_id
  apply ((tgt.differentiableAt (by simp)).comp z (f := fun w => L (s,w)) lhol).congr_of_eventuallyEq
  exact slice.tendsto.eventually eq

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

variable {B E Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace Y] [ChartedSpace E Y]

/- Li–Sheng, Proposition 2.24. Precompose a family of fiber
biholomorphisms with the normalizing automorphisms. Moving the source
chart center requires a change of coordinates even at a sampled point.
The geometric construction of the original family remains separate. -/

lemma correctionRegular (A : ComplexAtlas E Y)
    {R : B × Y → Y} {s : B} (h : ∀ᶠ t in 𝓝 s, SliceMaps E R t)
    (a d : Y) (hd : R (s,a) ∈ (chartAt E d).source) :
    ∀ᶠ p in 𝓝 (s,origin E a),
      R (p.1,(chartAt E a).symm p.2) ∈ (chartAt E d).source ∧
      ContDiffAt ℝ ∞ (correctionCoordinates R a d) p ∧
      DifferentiableAt ℂ (fun w => correctionCoordinates R a d (p.1,w)) p.2 := by
  have ha := mem_chart_source E a
  have ht : origin E a ∈ (chartAt E a).target := (chartAt E a).map_source ha
  have c := (correctionInCharts A h.self_of_nhds ha hd).1
  have lim : Tendsto (fun p : B × E => (p.1,(chartAt E a).symm p.2))
      (𝓝 (s,origin E a)) (𝓝 (s,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((back_limit E ha).comp continuousAt_snd.tendsto)
  filter_upwards [continuousAt_fst.tendsto.eventually h,
    continuousAt_snd.tendsto.eventually ((chartAt E a).open_target.eventually_mem ht),
    (c.tendsto.comp lim).eventually ((chartAt E d).open_source.eventually_mem hd)]
    with p hp hz hv
  have hc := (correctionInCharts A hp ((chartAt E a).map_target hz) hv).2
  rw [(chartAt E a).right_inv hz] at hc
  exact ⟨hv,hc⟩

lemma correctionLeft (A : ComplexAtlas E Y)
    {R S : B × Y → Y} {s : B} (h : ∀ᶠ t in 𝓝 s, SliceMaps E R t)
    (a d : Y) (hd : R (s,a) ∈ (chartAt E d).source)
    (inv : ∀ y, S (s,R (s,y)) = y) :
    ∀ᶠ z in 𝓝 (origin E a),
      correctionCoordinates S d a (s,correctionCoordinates R a d (s,z)) = z := by
  have c : ContinuousAt (fun z : E => (s,z)) (origin E a) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [c.tendsto.eventually (correctionRegular A h a d hd),
    (chartAt E a).open_target.eventually_mem
      ((chartAt E a).map_source (mem_chart_source E a))] with z hz ht
  simp only [correctionCoordinates,(chartAt E d).left_inv hz.1,inv,
    (chartAt E a).right_inv ht]

variable [NormedSpace ℂ B]

/-- Reparametrization preserves the local inverse germs and holomorphic
transition law. The last clause identifies the adjusted sampled charts
whenever the original chart is expressed at the moved source center. -/
theorem Family.reparametrize (A : ComplexAtlas E Y)
    {R S : B × Y → Y} {s : B} (H : Family B E Y s)
    (hr : ∀ᶠ t in 𝓝 s, SliceMaps E R t)
    (hs : ∀ᶠ t in 𝓝 s, SliceMaps E S t)
    (inv : ∀ y, S (s,R (s,y)) = y ∧ R (s,S (s,y)) = y) :
    ∃ K : Family B E Y s,
      (∀ a p, K.F a p = H.F (R (s,a))
        (p.1,correctionCoordinates R a (R (s,a)) p)) ∧
      ∀ (a : Y) (k : B × E → E),
        H.F (R (s,a)) =ᶠ[𝓝 (s,origin E (R (s,a)))]
          (fun p => k (p.1,change (R (s,a)) a p.2)) →
        K.F a =ᶠ[𝓝 (s,origin E a)] (fun p => k (p.1,coordinates R a p)) := by
  let r := fun a : Y => R (s,a)
  let J := fun (a : Y) (p : B × E) => (p.1,correctionCoordinates R a (r a) p)
  let L := fun (a : Y) (w : E) => correctionCoordinates S (r a) a (s,w)
  let F := fun a => H.F (r a) ∘ J a
  let G := fun a => L a ∘ H.G (r a)
  have hR (a : Y) := correctionRegular A hr a (r a) (mem_chart_source E (r a))
  have back (a : Y) : S (s,r a) ∈ (chartAt E a).source := by
    rw [show S (s,r a) = a from (inv a).1]
    exact mem_chart_source E a
  have rz (a : Y) : correctionCoordinates R a (r a) (s,origin E a) = origin E (r a) := by
    unfold correctionCoordinates
    rw [back_origin]
    rfl
  have jz (a : Y) : J a (s,origin E a) = (s,origin E (r a)) := by
    simp only [J,rz]
  have fz (a : Y) : F a (s,origin E a) = H.F (r a) (s,origin E (r a)) := by
    simp only [F,Function.comp_apply,jz]
  have jl (a : Y) : Tendsto (J a) (𝓝 (s,origin E a)) (𝓝 (s,origin E (r a))) := by
    have c : ContinuousAt (J a) (s,origin E a) :=
      continuousAt_fst.prodMk (hR a).self_of_nhds.2.1.continuousAt
    simpa only [jz] using c.tendsto
  have gl (a : Y) : Tendsto (H.G (r a)) (𝓝 (H.F (r a) (s,origin E (r a))))
      (𝓝 (origin E (r a))) := by
    have c := (H.inv_reg (r a)).self_of_nhds.continuousAt
    simpa only [(H.left (r a)).self_of_nhds] using c.tendsto
  have lr (a : Y) : ∀ᶠ w in 𝓝 (origin E (r a)), DifferentiableAt ℂ (L a) w := by
    have c : ContinuousAt (fun w : E => (s,w)) (origin E (r a)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.tendsto.eventually (correctionRegular A hs (r a) a (back a))]
      with w hw
    exact hw.2.2
  refine ⟨⟨F,G,?_,?_,?_,?_,?_⟩,fun _ _ => rfl,?_⟩
  · intro a
    filter_upwards [hR a,(jl a).eventually (H.reg (r a))] with p hp hq
    have hj : ContDiffAt ℝ ∞ (J a) p := contDiffAt_fst.prodMk hp.2.1
    exact ⟨hq.1.comp p hj,hq.2.comp p.2
      (f := fun w => correctionCoordinates R a (r a) (p.1,w)) hp.2.2⟩
  · intro a
    rw [fz]
    filter_upwards [H.inv_reg (r a),(gl a).eventually (lr a)] with w hw hl
    exact hl.comp w hw
  · intro a
    have c : ContinuousAt (fun z : E => (s,z)) (origin E a) :=
      continuousAt_const.prodMk continuousAt_id
    have sl : Tendsto (fun z => correctionCoordinates R a (r a) (s,z))
        (𝓝 (origin E a)) (𝓝 (origin E (r a))) :=
      (continuousAt_snd.tendsto.comp (jl a)).comp c.tendsto
    filter_upwards [sl.eventually (H.left (r a)),
      correctionLeft A hr a (r a) (mem_chart_source E (r a)) (fun y => (inv y).1)]
      with z hz he
    change L a (H.G (r a) (H.F (r a) (s,correctionCoordinates R a (r a) (s,z)))) = z
    rw [hz]
    exact he
  · intro a
    rw [fz]
    filter_upwards [H.right (r a),(gl a).eventually
      (correctionLeft A hs (r a) a (back a) (fun y => (inv y).2))] with w hw he
    change H.F (r a) (s,correctionCoordinates R a (r a)
      (s,correctionCoordinates S (r a) a (s,H.G (r a) w))) = w
    rw [he]
    exact hw
  · intro a
    have c : ContinuousAt (fun y : Y => (s,y)) a :=
      continuousAt_const.prodMk continuousAt_id
    have rc : ContinuousAt r a :=
      (correctionInCharts A hr.self_of_nhds (mem_chart_source E a)
        (mem_chart_source E (r a))).1.comp (f := fun y => (s,y)) c
    filter_upwards [rc.tendsto.eventually (H.transition (r a)),
      (chartAt E a).open_source.eventually_mem (mem_chart_source E a)] with x hx ha
    obtain ⟨g,hg,he⟩ := hx
    refine ⟨g,?_,?_⟩
    · rw [fz]
      exact hg
    have lim : Tendsto (fun p : B × E => (chartAt E x).symm p.2)
        (𝓝 (s,origin E x)) (𝓝 x) :=
      (back_limit E (mem_chart_source E x)).comp continuousAt_snd.tendsto
    filter_upwards [(jl x).eventually he,hR x,
      lim.eventually ((chartAt E a).open_source.eventually_mem ha)] with p hp hv hy
    simp only [F,Function.comp_apply,J,correctionCoordinates,change,
      (chartAt E a).left_inv hy,(chartAt E (r x)).left_inv hv.1] at hp ⊢
    exact hp
  · intro a k hk
    change F a =ᶠ[𝓝 (s,origin E a)] (fun p => k (p.1,coordinates R a p))
    filter_upwards [(jl a).eventually hk,hR a] with p hp hv
    change H.F (r a) (J a p) = k (p.1,coordinates R a p)
    refine hp.trans ?_
    exact congrArg (fun y : Y => k (p.1,chartAt E a y))
      ((chartAt E (r a)).left_inv hv.1)

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

variable {B E Y X ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace X]

/- Li–Sheng, Proposition 2.24, final implication. T is the inverse of a
smooth trivialization over a base coordinate neighborhood. The C i are
holomorphic projection charts on the total space. We construct the
inverse germs required by the normalization argument from the actual
partial homeomorphism. The passage from radial transport to these
coordinate hypotheses and the comparison of connection models remain
separate steps. -/

def forward (T : OpenPartialHomeomorph (B × Y) X)
    (c : OpenPartialHomeomorph X (B × E)) (a : Y) (p : B × E) : E :=
  (c (T (p.1,(chartAt E a).symm p.2))).2

def backward (T : OpenPartialHomeomorph (B × Y) X)
    (c : OpenPartialHomeomorph X (B × E)) (a : Y) (s : B) (w : E) : E :=
  chartAt E a (T.symm (c.symm (s,w))).2

/-- Coordinate conditions on the smooth trivialization and its fiberwise
holomorphic inverse, allowing arbitrary source and target chart centers. -/
def Compatible (T : OpenPartialHomeomorph (B × Y) X)
    (C : ι → OpenPartialHomeomorph X (B × E)) : Prop :=
  (∀ i (p : B × Y), p ∈ T.source → T p ∈ (C i).source →
    (C i (T p)).1 = p.1) ∧
  (∀ i j (x : X), x ∈ (C i).source → x ∈ (C j).source →
    DifferentiableAt ℂ (fun p => (C j ((C i).symm p)).2) (C i x)) ∧
  ∀ i (a : Y) (p : B × Y), p ∈ T.source → p.2 ∈ (chartAt E a).source →
    T p ∈ (C i).source →
    ContDiffAt ℝ ∞ (forward T (C i) a) (p.1,chartAt E a p.2) ∧
    DifferentiableAt ℂ (fun w => forward T (C i) a (p.1,w)) (chartAt E a p.2) ∧
    DifferentiableAt ℂ (backward T (C i) a p.1) (C i (T p)).2

variable {T : OpenPartialHomeomorph (B × Y) X}
    {C : ι → OpenPartialHomeomorph X (B × E)}

/-- A choice of projection chart at each image point gives a Family.
No regular dependence of the chosen chart index on the point is needed. -/
theorem familyOfTrivialization (h : Compatible T C) (s : B)
    (src : ∀ a : Y, (s,a) ∈ T.source) (k : Y → ι)
    (valid : ∀ a, T (s,a) ∈ (C (k a)).source) :
    ∃ H : Family B E Y s, ∀ a, H.F a = forward T (C (k a)) a := by
  let c := fun a => C (k a)
  let F := fun a => forward T (c a) a
  let G := fun a => backward T (c a) a s
  let J := fun (a : Y) (p : B × E) => (p.1,(chartAt E a).symm p.2)
  have jl (a : Y) : Tendsto (J a) (𝓝 (s,origin E a)) (𝓝 (s,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds
      ((back_limit E (mem_chart_source E a)).comp continuousAt_snd.tendsto)
  have ok (a : Y) : ∀ᶠ p in 𝓝 (s,origin E a),
      p.2 ∈ (chartAt E a).target ∧ J a p ∈ T.source ∧ T (J a p) ∈ (c a).source := by
    have tl := (T.continuousAt (src a)).tendsto.comp (jl a)
    filter_upwards [continuousAt_snd.tendsto.eventually
      ((chartAt E a).open_target.eventually_mem
        ((chartAt E a).map_source (mem_chart_source E a))),
      (jl a).eventually (T.open_source.eventually_mem (src a)),
      tl.eventually ((c a).open_source.eventually_mem (valid a))] with p hz hp hx
    exact ⟨hz,hp,hx⟩
  have pair (a : Y) (p : B × E) (hp : J a p ∈ T.source)
      (hx : T (J a p) ∈ (c a).source) :
      c a (T (J a p)) = (p.1,F a p) :=
    Prod.ext (h.1 (k a) (J a p) hp hx) rfl
  have center (a : Y) : c a (T (s,a)) = (s,F a (s,origin E a)) := by
    have hv := (ok a).self_of_nhds
    have he := pair a (s,origin E a) hv.2.1 hv.2.2
    simpa only [J,back_origin] using he
  let Q := fun (a : Y) (w : E) => (c a).symm (s,w)
  let W := fun (a : Y) (w : E) => T.symm (Q a w)
  have invGood (a : Y) : ∀ᶠ w in 𝓝 (F a (s,origin E a)),
      W a w ∈ T.source ∧ (W a w).2 ∈ (chartAt E a).source ∧
      c a (T (W a w)) = (s,w) ∧ (W a w).1 = s ∧ T (W a w) ∈ (c a).source := by
    have lim : Tendsto (fun w : E => (s,w)) (𝓝 (F a (s,origin E a)))
        (𝓝 (c a (T (s,a)))) := by
      rw [center]
      exact continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
    have ql : Tendsto (Q a) (𝓝 (F a (s,origin E a))) (𝓝 (T (s,a))) := by
      have hl := ((c a).symm.continuousAt ((c a).map_source (valid a))).tendsto.comp lim
      rw [(c a).left_inv (valid a)] at hl
      exact hl
    have wl : Tendsto (W a) (𝓝 (F a (s,origin E a))) (𝓝 (s,a)) := by
      have hl := (T.symm.continuousAt (T.map_source (src a))).tendsto.comp ql
      rw [T.left_inv (src a)] at hl
      exact hl
    filter_upwards [lim.eventually ((c a).open_target.eventually_mem
        ((c a).map_source (valid a))),
      ql.eventually (T.open_target.eventually_mem (T.map_source (src a))),
      (continuousAt_snd.tendsto.comp wl).eventually
        ((chartAt E a).open_source.eventually_mem (mem_chart_source E a))]
      with w hw hq hy
    have hp : W a w ∈ T.source := T.map_target hq
    have eq : T (W a w) = Q a w := T.right_inv hq
    have hx : T (W a w) ∈ (c a).source := by
      rw [eq]
      exact (c a).map_target hw
    have hc : c a (T (W a w)) = (s,w) := by
      rw [eq]
      exact (c a).right_inv hw
    have hs := h.1 (k a) (W a w) hp hx
    exact ⟨hp,hy,hc,hs.symm.trans (congrArg Prod.fst hc),hx⟩
  refine ⟨⟨F,G,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro a
    filter_upwards [ok a] with p hv
    obtain ⟨hz,hp,hx⟩ := hv
    have hd := h.2.2 (k a) a (J a p) hp ((chartAt E a).map_target hz) hx
    have he : chartAt E a (J a p).2 = p.2 := (chartAt E a).right_inv hz
    rw [he] at hd
    exact ⟨hd.1,hd.2.1⟩
  · intro a
    filter_upwards [invGood a] with w hv
    obtain ⟨hp,hy,hc,hs,hx⟩ := hv
    have hd := (h.2.2 (k a) a (W a w) hp hy hx).2.2
    change DifferentiableAt ℂ (backward T (c a) a (W a w).1)
      (c a (T (W a w))).2 at hd
    rw [hs,hc] at hd
    exact hd
  · intro a
    have sl : ContinuousAt (fun z : E => (s,z)) (origin E a) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [sl.tendsto.eventually (ok a)] with w hv
    obtain ⟨hz,hp,hx⟩ := hv
    change chartAt E a (T.symm ((c a).symm (s,F a (s,w)))).2 = w
    have he : c a (T (J a (s,w))) = (s,F a (s,w)) := pair a (s,w) hp hx
    rw [← he,(c a).left_inv hx,T.left_inv hp]
    exact (chartAt E a).right_inv hz
  · intro a
    filter_upwards [invGood a] with w hv
    obtain ⟨_,hy,hc,hs,_⟩ := hv
    have he : J a (s,G a w) = W a w := by
      apply Prod.ext
      · exact hs.symm
      · exact (chartAt E a).left_inv hy
    change (c a (T (J a (s,G a w)))).2 = w
    rw [he,hc]
  · intro a
    have sl : ContinuousAt (fun y : Y => (s,y)) a :=
      continuousAt_const.prodMk continuousAt_id
    have tl : Tendsto (fun y : Y => T (s,y)) (𝓝 a) (𝓝 (T (s,a))) :=
      (T.continuousAt (src a)).tendsto.comp sl.tendsto
    filter_upwards [tl.eventually ((c a).open_source.eventually_mem (valid a)),
      (chartAt E a).open_source.eventually_mem (mem_chart_source E a)] with x hx ha
    refine ⟨fun p => (c a ((c x).symm p)).2,?_,?_⟩
    · rw [← center x]
      exact h.2.1 (k x) (k a) (T (s,x)) (valid x) hx
    have lim : Tendsto (fun p : B × E => (chartAt E x).symm p.2)
        (𝓝 (s,origin E x)) (𝓝 x) :=
      (back_limit E (mem_chart_source E x)).comp continuousAt_snd.tendsto
    filter_upwards [ok x,lim.eventually ((chartAt E a).open_source.eventually_mem ha)]
      with p hv hy
    have he : J a (p.1,change x a p.2) = J x p := by
      exact Prod.ext rfl ((chartAt E a).left_inv hy)
    change (c a (T (J a (p.1,change x a p.2)))).2 =
      (c a ((c x).symm (p.1,F x p))).2
    rw [he,← pair x p hv.2.1 hv.2.2,(c x).left_inv hv.2.2]

variable [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ E] [CompactSpace Y] [T2Space Y]

/-- Normalize a genuine smooth fiberwise biholomorphic trivialization.
The moving chart choices keep each of the finitely many sampled target
charts fixed near the central fiber. The resulting joint derivative is
obtained at every point of every sufficiently nearby fiber. -/
theorem normalizeTrivialization (A : ComplexAtlas E Y) (h : Compatible T C)
    (cover : ∀ p ∈ T.source, ∃ i, T p ∈ (C i).source)
    (b : B) (src : ∀ a : Y, (b,a) ∈ T.source) :
    ∃ R S : B × Y → Y, SmoothCorrection E b R ∧ SmoothCorrection E b S ∧
      ∀ᶠ s in 𝓝 b, (∀ a : Y, (s,a) ∈ T.source) ∧
        SliceMaps E R s ∧ SliceMaps E S s ∧
        (∀ y, S (s,R (s,y)) = y ∧ R (s,S (s,y)) = y) ∧
        ∀ a : Y, ∃ i, T (s,R (s,a)) ∈ (C i).source ∧
          DifferentiableAt ℂ (fun p : B × E =>
            (C i (T (p.1,R (p.1,(chartAt E a).symm p.2)))).2) (s,origin E a) := by
  choose j hj using fun a : Y => cover (b,a) (src a)
  obtain ⟨H₀,h₀⟩ := familyOfTrivialization h b src j hj
  obtain ⟨r,q,R,S,_,hr,hs,good⟩ := normalizedFamily A b H₀
  refine ⟨R,S,hr,hs,?_⟩
  have tube : ∀ᶠ s in 𝓝 b, ∀ a : Y, (s,a) ∈ T.source := by
    have ev : ∀ᶠ s in 𝓝 b, ∀ a ∈ (univ : Set Y), (s,a) ∈ T.source := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro a _
      exact T.open_source.eventually_mem (src a)
    exact ev.mono fun _ hv a => hv a (mem_univ _)
  have samples : ∀ᶠ s in 𝓝 b, ∀ i : Index E Y,
      T (s,R (s,r.point i)) ∈ (C (j (r.point i))).source ∧
      R (s,r.point i) ∈ (chartAt E (r.point i)).source := by
    apply eventually_all.mpr
    intro i
    let a := r.point i
    have ha := mem_chart_source E a
    have hd : R (b,a) ∈ (chartAt E a).source := by
      rw [hr.1]
      exact ha
    have rc := (correctionInCharts A (sliceMaps hr).self_of_nhds ha hd).1
    have sl : ContinuousAt (fun t : B => (t,a)) b :=
      continuousAt_id.prodMk continuousAt_const
    have rl : Tendsto (fun t : B => R (t,a)) (𝓝 b) (𝓝 a) := by
      have hl := rc.tendsto.comp sl.tendsto
      rw [hr.1] at hl
      exact hl
    have tl : Tendsto (fun t : B => T (t,R (t,a))) (𝓝 b) (𝓝 (T (b,a))) :=
      (T.continuousAt (src a)).tendsto.comp (continuousAt_id.tendsto.prodMk_nhds rl)
    exact (tl.eventually ((C (j a)).open_source.eventually_mem (hj a))).and
      (rl.eventually ((chartAt E a).open_source.eventually_mem ha))
  filter_upwards [tube,samples,eventually_eventually_nhds.mpr good] with s hsrc hsample hu
  obtain ⟨hr₁,hs₁,inv,_,test⟩ := hu.self_of_nhds
  have hr' : ∀ᶠ t in 𝓝 s, SliceMaps E R t := hu.mono fun _ hv => hv.1
  have hs' : ∀ᶠ t in 𝓝 s, SliceMaps E S t := hu.mono fun _ hv => hv.2.1
  have pick (y : Y) : ∃ i, T (s,y) ∈ (C i).source ∧
      (T (s,y) ∈ (C (j (S (s,y)))).source → i = j (S (s,y))) := by
    by_cases hy : T (s,y) ∈ (C (j (S (s,y)))).source
    · exact ⟨_,hy,fun _ => rfl⟩
    · obtain ⟨i,hi⟩ := cover (s,y) (hsrc y)
      exact ⟨i,hi,fun bad => False.elim (hy bad)⟩
  choose k hk keep using pick
  obtain ⟨H,hF⟩ := familyOfTrivialization h s hsrc k hk
  obtain ⟨K,eq,agree⟩ := Family.reparametrize A H hr' hs' inv
  have matchSamples : ∀ i, K.F (r.point i) =ᶠ[𝓝 (s,origin E (r.point i))]
      adjusted H₀ R (r.point i) := by
    intro i
    let a := r.point i
    have idx : k (R (s,a)) = j a := by
      have he := keep (R (s,a))
      rw [(inv a).1] at he
      exact he (hsample i).1
    apply agree a (H₀.F a)
    rw [hF,idx,h₀]
    have lim : Tendsto (fun p : B × E => (chartAt E (R (s,a))).symm p.2)
        (𝓝 (s,origin E (R (s,a)))) (𝓝 (R (s,a))) :=
      (back_limit E (mem_chart_source E (R (s,a)))).comp continuousAt_snd.tendsto
    filter_upwards [lim.eventually
      ((chartAt E a).open_source.eventually_mem (hsample i).2)] with p hp
    simp only [forward,change,(chartAt E a).left_inv hp]
  have hol := test K matchSamples
  refine ⟨hsrc,hr₁,hs₁,inv,?_⟩
  intro a
  refine ⟨k (R (s,a)),hk _,?_⟩
  apply (hol a).congr_of_eventuallyEq
  filter_upwards [correctionRegular A hr' a (R (s,a))
    (mem_chart_source E (R (s,a)))] with p hp
  rw [eq,hF]
  simp only [forward,correctionCoordinates,(chartAt E (R (s,a))).left_inv hp.1]

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

variable {B E Y X ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace X]

/- Li–Sheng, Proposition 2.24, final implication. The correction acts
on the whole compact model simultaneously. Restricting the original
trivialization to an open base neighborhood gives an actual partial
homeomorphism with the same fibers and a specified inverse. The radial
construction and comparison of connection models remain separate. -/

lemma correctedChart (T : OpenPartialHomeomorph (B × Y) X)
    (U : Set B) (hu : IsOpen U) (R S : B × Y → Y)
    (src : ∀ s ∈ U, ∀ y : Y, (s,y) ∈ T.source)
    (cr : ∀ p : B × Y, p.1 ∈ U → ContinuousAt R p)
    (cs : ∀ p : B × Y, p.1 ∈ U → ContinuousAt S p)
    (inv : ∀ s ∈ U, ∀ y, S (s,R (s,y)) = y ∧ R (s,S (s,y)) = y) :
    ∃ e : OpenPartialHomeomorph (B × Y) X,
      e.source = U ×ˢ (univ : Set Y) ∧
      e.target = T.target ∩ T.symm ⁻¹' (U ×ˢ (univ : Set Y)) ∧
      (∀ p, e p = T (p.1,R p)) ∧
      (∀ x, e.symm x = ((T.symm x).1,S (T.symm x))) ∧
      ∀ p ∈ e.source, T.symm (e p) = (p.1,R p) := by
  let D := U ×ˢ (univ : Set Y)
  let F := fun p : B × Y => (p.1,R p)
  let G := fun p : B × Y => (p.1,S p)
  have od : IsOpen D := hu.prod isOpen_univ
  have fs (p : B × Y) (hp : p ∈ D) : F p ∈ T.source := src p.1 hp.1 (R p)
  have fd (p : B × Y) (hp : p ∈ D) : F p ∈ D := ⟨hp.1,mem_univ _⟩
  have gd (p : B × Y) (hp : p ∈ D) : G p ∈ D := ⟨hp.1,mem_univ _⟩
  have gf (p : B × Y) (hp : p ∈ D) : G (F p) = p :=
    Prod.ext rfl (inv p.1 hp.1 p.2).1
  have fg (p : B × Y) (hp : p ∈ D) : F (G p) = p :=
    Prod.ext rfl (inv p.1 hp.1 p.2).2
  let e : OpenPartialHomeomorph (B × Y) X :=
    { toFun := T ∘ F
      invFun := G ∘ T.symm
      source := D
      target := T.target ∩ T.symm ⁻¹' D
      map_source' := by
        intro p hp
        refine ⟨T.map_source (fs p hp),?_⟩
        change T.symm (T (F p)) ∈ D
        rw [T.left_inv (fs p hp)]
        exact fd p hp
      map_target' := by
        intro x hx
        exact gd (T.symm x) hx.2
      left_inv' := by
        intro p hp
        change G (T.symm (T (F p))) = p
        rw [T.left_inv (fs p hp),gf p hp]
      right_inv' := by
        intro x hx
        change T (F (G (T.symm x))) = x
        rw [fg (T.symm x) hx.2,T.right_inv hx.1]
      open_source := od
      open_target := T.symm.isOpen_inter_preimage od
      continuousOn_toFun := by
        intro p hp
        have cf : ContinuousAt F p := continuousAt_fst.prodMk (cr p hp.1)
        exact ((T.continuousAt (fs p hp)).comp (f := F) cf).continuousWithinAt
      continuousOn_invFun := by
        intro x hx
        have cg : ContinuousAt G (T.symm x) :=
          continuousAt_fst.prodMk (cs (T.symm x) hx.2.1)
        exact (cg.comp (f := T.symm) (T.symm.continuousAt hx.1)).continuousWithinAt }
  exact ⟨e,rfl,rfl,fun _ => rfl,fun _ => rfl,fun p hp => T.left_inv (fs p hp)⟩

variable {T : OpenPartialHomeomorph (B × Y) X}
    {C : ι → OpenPartialHomeomorph X (B × E)}

/-- The first coordinate of a projection chart is the base coordinate.
A joint derivative of the second coordinate in one chart therefore gives
the full joint derivative in every overlapping projection chart. -/
lemma derivativeInProjectionCharts (h : Compatible T C)
    (e : OpenPartialHomeomorph (B × Y) X)
    (proj : ∀ p ∈ e.source, ∀ i, e p ∈ (C i).source → (C i (e p)).1 = p.1)
    {s : B} {a : Y} (he : (s,a) ∈ e.source) {i : ι}
    (hi : e (s,a) ∈ (C i).source)
    (hd : DifferentiableAt ℂ (forward e (C i) a) (s,origin E a))
    (j : ι) (hj : e (s,a) ∈ (C j).source) :
    DifferentiableAt ℂ (fun p : B × E =>
      C j (e (p.1,(chartAt E a).symm p.2))) (s,origin E a) := by
  let J := fun p : B × E => (p.1,(chartAt E a).symm p.2)
  let z := (s,origin E a)
  have jz : J z = (s,a) := by simp only [J,z,back_origin]
  have jl : Tendsto J (𝓝 z) (𝓝 (s,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds
      ((back_limit E (mem_chart_source E a)).comp continuousAt_snd.tendsto)
  have el := (e.continuousAt he).tendsto.comp jl
  have good (k : ι) (hk : e (s,a) ∈ (C k).source) :
      ∀ᶠ p in 𝓝 z, J p ∈ e.source ∧ e (J p) ∈ (C k).source :=
    (jl.eventually (e.open_source.eventually_mem he)).and
      (el.eventually ((C k).open_source.eventually_mem hk))
  let L := fun p => C i (e (J p))
  have dl : DifferentiableAt ℂ L z := by
    apply (differentiableAt_fst.prodMk hd).congr_of_eventuallyEq
    filter_upwards [good i hi] with p hp
    exact Prod.ext (proj (J p) hp.1 i hp.2) rfl
  let g := fun p => (C j ((C i).symm p)).2
  have dg : DifferentiableAt ℂ g (L z) := by
    unfold L
    rw [jz]
    exact h.2.1 i j (e (s,a)) hi hj
  apply (differentiableAt_fst.prodMk (dg.comp z dl)).congr_of_eventuallyEq
  filter_upwards [good i hi,good j hj] with p hp hq
  refine Prod.ext (proj (J p) hq.1 j hq.2) ?_
  change (C j (e (J p))).2 = (C j ((C i).symm (C i (e (J p))))).2
  rw [(C i).left_inv hp.2]

variable [IsScalarTower ℝ ℂ E]

/-- The inverse on a fixed fiber is the original holomorphic inverse
followed by the inverse correcting automorphism. The base coordinate
identity is used on a neighborhood, as required for the derivative. -/
lemma correctedFiberInverse (A : ComplexAtlas E Y) (h : Compatible T C)
    (e : OpenPartialHomeomorph (B × Y) X) (S : B × Y → Y)
    (ei : ∀ x, e.symm x = ((T.symm x).1,S (T.symm x)))
    {s : B} {a y : Y} (hs : SliceMaps E S s) (hy : S (s,y) = a)
    (src : (s,y) ∈ T.source) (i : ι) (hi : T (s,y) ∈ (C i).source) :
    DifferentiableAt ℂ (backward e (C i) a s) (C i (T (s,y))).2 := by
  let x := T (s,y)
  let z := (C i x).2
  let Q := fun w : E => T.symm ((C i).symm (s,w))
  have pair : (s,z) = C i x := Prod.ext (h.1 i (s,y) src hi).symm rfl
  have qz : Q z = (s,y) := by
    unfold Q
    rw [pair,(C i).left_inv hi,T.left_inv src]
  have lim : Tendsto (fun w : E => (s,w)) (𝓝 z) (𝓝 (C i x)) := by
    rw [← pair]
    exact continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  have xl : Tendsto (fun w : E => (C i).symm (s,w)) (𝓝 z) (𝓝 x) := by
    have l := ((C i).symm.continuousAt ((C i).map_source hi)).tendsto.comp lim
    rw [(C i).left_inv hi] at l
    exact l
  have ql : Tendsto Q (𝓝 z) (𝓝 (s,y)) := by
    have l := (T.symm.continuousAt (T.map_source src)).tendsto.comp xl
    rw [T.left_inv src] at l
    exact l
  have ha : S (s,y) ∈ (chartAt E a).source := by
    rw [hy]
    exact mem_chart_source E a
  have hd := (correctionInCharts A hs (mem_chart_source E y) ha).2.2
  have db : DifferentiableAt ℂ (backward T (C i) y s) z :=
    (h.2.2 i y (s,y) src (mem_chart_source E y) hi).2.2
  have bz : backward T (C i) y s z = chartAt E y y := by
    change chartAt E y (Q z).2 = chartAt E y y
    rw [qz]
  rw [← bz] at hd
  apply (hd.comp z db).congr_of_eventuallyEq
  filter_upwards [lim.eventually ((C i).open_target.eventually_mem ((C i).map_source hi)),
    xl.eventually (T.open_target.eventually_mem (T.map_source src)),
    (continuousAt_snd.tendsto.comp ql).eventually
      ((chartAt E y).open_source.eventually_mem (mem_chart_source E y))] with w hw ht hv
  have tq : T (Q w) = (C i).symm (s,w) := T.right_inv ht
  have hc : T (Q w) ∈ (C i).source := by
    rw [tq]
    exact (C i).map_target hw
  have fst := h.1 i (Q w) (T.map_target ht) hc
  rw [tq,(C i).right_inv hw] at fst
  change chartAt E a (e.symm ((C i).symm (s,w))).2 =
    chartAt E a (S (s,(chartAt E y).symm (chartAt E y (Q w).2)))
  change (Q w).2 ∈ (chartAt E y).source at hv
  rw [ei,(chartAt E y).left_inv hv]
  have he : Q w = (s,(Q w).2) := Prod.ext fst.symm rfl
  exact congrArg (fun p : B × Y => chartAt E a (S p)) he

variable [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [FiniteDimensional ℂ E] [CompactSpace Y] [T2Space Y]

/-- The normalized trivialization is jointly holomorphic in every
projection chart, with holomorphic fiber inverses. The remaining inverse
regularity step can use the block triangular derivative of this map. -/
theorem normalizedProductChart (A : ComplexAtlas E Y) (h : Compatible T C)
    (cover : ∀ p ∈ T.source, ∃ i, T p ∈ (C i).source)
    (b : B) (src : ∀ a : Y, (b,a) ∈ T.source) :
    ∃ (U : Set B) (e : OpenPartialHomeomorph (B × Y) X),
      IsOpen U ∧ b ∈ U ∧ e.source = U ×ˢ (univ : Set Y) ∧
      e.target = T.target ∩ T.symm ⁻¹' (U ×ˢ (univ : Set Y)) ∧
      (∀ p ∈ e.source, (T.symm (e p)).1 = p.1) ∧
      (∀ x ∈ e.target, (e.symm x).1 = (T.symm x).1) ∧
      ∀ s ∈ U, ∀ a : Y, (∃ i, e (s,a) ∈ (C i).source) ∧
        ∀ i, e (s,a) ∈ (C i).source →
          (C i (e (s,a))).1 = s ∧
          DifferentiableAt ℂ (fun p : B × E =>
            C i (e (p.1,(chartAt E a).symm p.2))) (s,origin E a) ∧
          DifferentiableAt ℂ (backward e (C i) a s) (C i (e (s,a))).2 := by
  obtain ⟨R,S,_,_,good⟩ := normalizeTrivialization A h cover b src
  obtain ⟨U,sub,ou,bu⟩ := mem_nhds_iff.mp good
  have cr (p : B × Y) (hp : p.1 ∈ U) : ContinuousAt R p := by
    obtain ⟨c,_,_,hc,_⟩ := (sub hp).2.1 p.2
    exact hc
  have cs (p : B × Y) (hp : p.1 ∈ U) : ContinuousAt S p := by
    obtain ⟨c,_,_,hc,_⟩ := (sub hp).2.2.1 p.2
    exact hc
  obtain ⟨e,es,et,ef,ei,ep⟩ := correctedChart T U ou R S
    (fun _ hu => (sub hu).1) cr cs (fun _ hu => (sub hu).2.2.2.1)
  have proj (p : B × Y) (hp : p ∈ e.source) (i : ι)
      (hi : e p ∈ (C i).source) : (C i (e p)).1 = p.1 := by
    rw [es] at hp
    rw [ef] at hi ⊢
    exact h.1 i (p.1,R p) ((sub hp.1).1 _) hi
  refine ⟨U,e,ou,bu,es,et,fun p hp => by rw [ep p hp],
    fun x _ => by rw [ei x],?_⟩
  intro s hu a
  have he : (s,a) ∈ e.source := by rw [es]; exact ⟨hu,mem_univ _⟩
  obtain ⟨hs,_,hs',inv,test⟩ := sub hu
  obtain ⟨i,hi,hd⟩ := test a
  have hi' : e (s,a) ∈ (C i).source := by rw [ef]; exact hi
  have df : DifferentiableAt ℂ (forward e (C i) a) (s,origin E a) := by
    unfold forward
    simp only [ef]
    exact hd
  refine ⟨⟨i,hi'⟩,?_⟩
  intro j hj
  refine ⟨proj _ he j hj,derivativeInProjectionCharts h e proj he hi' df j hj,?_⟩
  rw [ef] at hj ⊢
  exact correctedFiberInverse A h e S ei hs' (inv a).1 (hs _) j hj

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

variable {B E : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/- Li–Sheng, Proposition 2.24, final implication. The normalized map
preserves the base coordinate. Its derivative is injective because the
vertical derivative has a left inverse. Equal finite dimensions then give
joint holomorphicity of the inverse, including zero-dimensional factors.
The radial chart construction and connection comparisons remain separate. -/

lemma inverseOfFiberDerivative (e : OpenPartialHomeomorph (B × E) (B × E))
    {s : B} {z : E} (hp : (s,z) ∈ e.source)
    (proj : ∀ᶠ p in 𝓝 (s,z), (e p).1 = p.1)
    (hf : DifferentiableAt ℂ e (s,z))
    (hg : DifferentiableAt ℂ (fun w => (e.symm (s,w)).2) (e (s,z)).2) :
    DifferentiableAt ℂ e.symm (e (s,z)) := by
  let L := fderiv ℂ e (s,z)
  let k := fun w : E => (e.symm (s,w)).2
  have dl : HasFDerivAt e L (s,z) := hf.hasFDerivAt
  have fstEq : (ContinuousLinearMap.fst ℂ B E) ∘ e =ᶠ[𝓝 (s,z)]
      (ContinuousLinearMap.fst ℂ B E) := proj
  have d₁ := ((ContinuousLinearMap.fst ℂ B E).hasFDerivAt.comp (s,z) dl).unique
    ((ContinuousLinearMap.fst ℂ B E).hasFDerivAt.congr_of_eventuallyEq fstEq)
  have sl : ContinuousAt (fun w : E => (s,w)) z :=
    continuousAt_const.prodMk continuousAt_id
  have back : k ∘ ((ContinuousLinearMap.snd ℂ B E) ∘ e) ∘ Prod.mk s =ᶠ[𝓝 z] id := by
    filter_upwards [sl.tendsto.eventually proj,
      sl.tendsto.eventually (e.open_source.eventually_mem hp)] with w hw hs
    have pair : (s,(e (s,w)).2) = e (s,w) := Prod.ext hw.symm rfl
    change (e.symm (s,(e (s,w)).2)).2 = w
    rw [pair,e.left_inv hs]
  have dv := ((ContinuousLinearMap.snd ℂ B E).hasFDerivAt.comp (s,z) dl).comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) s z)
  have dk : DifferentiableAt ℂ k (e (s,z)).2 := hg
  have dkv := dk.hasFDerivAt.comp z dv
  have dback := (hasFDerivAt_id (𝕜 := ℂ) z).congr_of_eventuallyEq back
  have d₂ := dkv.unique dback
  have zero (v : B × E) (hv : L v = 0) : v = 0 := by
    have h₁ : (L v).1 = v.1 := DFunLike.congr_fun d₁ v
    have h₂ : fderiv ℂ k (e (s,z)).2 (L (0,v.2)).2 = v.2 :=
      DFunLike.congr_fun d₂ v.2
    rw [hv] at h₁
    have he : ((0 : B),v.2) = v := Prod.ext h₁ rfl
    rw [he,hv,show (0 : B × E).2 = 0 from rfl,map_zero] at h₂
    exact Prod.ext h₁.symm h₂.symm
  have inj : Function.Injective L.toLinearMap := by
    intro v w h
    apply sub_eq_zero.mp
    apply zero
    change L v = L w at h
    rw [map_sub,h,sub_self]
  have surj : Function.Surjective L.toLinearMap := by
    rw [← LinearMap.injective_iff_surjective]
    exact inj
  let D : (B × E) ≃L[ℂ] (B × E) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  have dd : HasFDerivAt e (D : (B × E) →L[ℂ] (B × E)) (e.symm (e (s,z))) := by
    rw [e.left_inv hp]
    exact dl
  have di : HasFDerivAt e.symm (D.symm : (B × E) →L[ℂ] (B × E)) (e (s,z)) := by
    apply OpenPartialHomeomorph.hasFDerivAt_symm
    · exact e.map_source hp
    · exact dd
  exact di.differentiableAt

variable {Y X : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace X]

/-- Apply the block derivative argument to the actual product and
projection charts used by normalizedProductChart. -/
theorem inverseInProjectionChart
    (e : OpenPartialHomeomorph (B × Y) X)
    (c : OpenPartialHomeomorph X (B × E))
    (proj : ∀ p ∈ e.source, e p ∈ c.source → (c (e p)).1 = p.1)
    {s : B} {a : Y} (he : (s,a) ∈ e.source) (hc : e (s,a) ∈ c.source)
    (hf : DifferentiableAt ℂ (fun p : B × E =>
      c (e (p.1,(chartAt E a).symm p.2))) (s,origin E a))
    (hg : DifferentiableAt ℂ (backward e c a s) (c (e (s,a))).2) :
    DifferentiableAt ℂ (fun p : B × E =>
      ((e.symm (c.symm p)).1,chartAt E a (e.symm (c.symm p)).2)) (c (e (s,a))) := by
  let P := (OpenPartialHomeomorph.refl B).prod (chartAt E a)
  let F := (P.symm.trans e).trans c
  have ha : (s,a) ∈ P.source := ⟨mem_univ _,mem_chart_source E a⟩
  have hz : P.symm (s,origin E a) = (s,a) := P.left_inv ha
  have val : F (s,origin E a) = c (e (s,a)) := by
    change c (e (P.symm (s,origin E a))) = _
    rw [hz]
  have hp : (s,origin E a) ∈ F.source := by
    change ((s,origin E a) ∈ P.target ∧ P.symm (s,origin E a) ∈ e.source) ∧
      e (P.symm (s,origin E a)) ∈ c.source
    rw [hz]
    exact ⟨⟨P.map_source ha,he⟩,hc⟩
  have pr : ∀ᶠ p in 𝓝 (s,origin E a), (F p).1 = p.1 := by
    filter_upwards [F.open_source.eventually_mem hp] with p h
    exact proj (P.symm p) h.1.2 h.2
  have db : DifferentiableAt ℂ (fun w => (F.symm (s,w)).2)
      (F (s,origin E a)).2 := by
    rw [val]
    exact hg
  have di := inverseOfFiberDerivative F hp pr hf db
  rw [val] at di
  exact di

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

variable {B S Y X : Type*} [TopologicalSpace S] [TopologicalSpace Y]
    [TopologicalSpace X]

variable {E ι : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ B] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [CompactSpace Y] [T2Space Y]
    {T : OpenPartialHomeomorph (B × Y) X}
    {C : ι → OpenPartialHomeomorph X (B × E)}

/-- The normalized product chart descends from base coordinates to an
open neighborhood in the original base. Its image is the entire inverse
image of that neighborhood. Both coordinate maps are jointly complex
differentiable, including at points of zero-dimensional fibers. -/
theorem holomorphicProductOverBase (A : ComplexAtlas E Y) (h : Compatible T C)
    (β : OpenPartialHomeomorph S B) (f : X → S)
    (ts : T.source = β.target ×ˢ (univ : Set Y))
    (tt : T.target = f ⁻¹' β.source)
    (base : ∀ p ∈ T.source, f (T p) = β.symm p.1)
    (cover : ∀ p ∈ T.source, ∃ i, T p ∈ (C i).source)
    (b : S) (hb : b ∈ β.source) :
    ∃ (U : Set S) (e : OpenPartialHomeomorph (S × Y) X),
      IsOpen U ∧ b ∈ U ∧ U ⊆ β.source ∧
      e.source = U ×ˢ (univ : Set Y) ∧ e.target = f ⁻¹' U ∧
      (∀ p ∈ e.source, f (e p) = p.1) ∧
      (∀ x ∈ e.target, (e.symm x).1 = f x) ∧
      ∀ s ∈ U, ∀ a : Y, (∃ i, e (s,a) ∈ (C i).source) ∧
        ∀ i, e (s,a) ∈ (C i).source →
          (C i (e (s,a))).1 = β s ∧
          DifferentiableAt ℂ (fun p : B × E =>
            C i (e (β.symm p.1,(chartAt E a).symm p.2))) (β s,origin E a) ∧
          DifferentiableAt ℂ (fun p : B × E =>
            (β (e.symm ((C i).symm p)).1,
              chartAt E a (e.symm ((C i).symm p)).2)) (C i (e (s,a))) := by
  have src (a : Y) : (β b,a) ∈ T.source := by
    rw [ts]
    exact ⟨β.map_source hb,mem_univ _⟩
  obtain ⟨V,d,ov,bv,ds,dt,dp,di,reg⟩ :=
    normalizedProductChart A h cover (β b) src
  let U := β.source ∩ β ⁻¹' V
  let P := β.prod (OpenPartialHomeomorph.refl Y)
  let e := P.trans d
  have bt (x : X) (hx : x ∈ T.target) : β (f x) = (T.symm x).1 := by
    have hm := T.map_target hx
    have he := base (T.symm x) hm
    rw [T.right_inv hx] at he
    rw [he]
    rw [ts] at hm
    exact β.right_inv hm.1
  have sat (x : X) : x ∈ d.target ↔ f x ∈ U := by
    rw [dt]
    constructor
    · intro hx
      have ht := hx.1
      rw [tt] at ht
      refine ⟨ht,?_⟩
      change β (f x) ∈ V
      rw [bt x hx.1]
      exact hx.2.1
    · intro hx
      have ht : x ∈ T.target := by
        rw [tt]
        exact hx.1
      refine ⟨ht,?_,mem_univ _⟩
      change (T.symm x).1 ∈ V
      rw [← bt x ht]
      exact hx.2
  have inside (x : X) (hx : x ∈ d.target) : (d.symm x).1 ∈ β.target := by
    rw [di x hx]
    have ht := hx
    rw [dt] at ht
    rw [← bt x ht.1]
    exact β.map_source ((sat x).mp hx).1
  have es : e.source = U ×ˢ (univ : Set Y) := by
    apply Set.ext
    intro p
    change ((p.1 ∈ β.source ∧ p.2 ∈ (univ : Set Y)) ∧
      (β p.1,p.2) ∈ d.source) ↔ p ∈ U ×ˢ (univ : Set Y)
    rw [ds]
    exact ⟨fun hp => ⟨⟨hp.1.1,hp.2.1⟩,hp.1.2⟩,
      fun hp => ⟨⟨hp.1.1,hp.2⟩,hp.1.2,hp.2⟩⟩
  have et : e.target = f ⁻¹' U := by
    apply Set.ext
    intro x
    change (x ∈ d.target ∧ d.symm x ∈ P.target) ↔ f x ∈ U
    constructor
    · exact fun hx => (sat x).mp hx.1
    · intro hx
      have hd := (sat x).mpr hx
      exact ⟨hd,inside x hd,mem_univ _⟩
  have fd (p : B × Y) (hp : p ∈ d.source) : f (d p) = β.symm p.1 := by
    have hx := d.map_source hp
    rw [dt] at hx
    have he := base _ (T.map_target hx.1)
    rw [T.right_inv hx.1,dp p hp] at he
    exact he
  have fe (p : S × Y) (hp : p ∈ e.source) : f (e p) = p.1 :=
    (fd (P p) hp.2).trans (β.left_inv hp.1.1)
  have ie (x : X) (hx : x ∈ e.target) : (e.symm x).1 = f x := by
    have he := fe _ (e.map_target hx)
    rw [e.right_inv hx] at he
    exact he.symm
  have pr (i : ι) (p : B × Y) (hp : p ∈ d.source)
      (hi : d p ∈ (C i).source) : (C i (d p)).1 = p.1 := by
    rw [ds] at hp
    exact ((reg p.1 hp.1 p.2).2 i hi).1
  refine ⟨U,e,β.isOpen_inter_preimage ov,⟨hb,bv⟩,fun _ hx => hx.1,
    es,et,fe,ie,?_⟩
  intro s hs a
  have hd : (β s,a) ∈ d.source := by
    rw [ds]
    exact ⟨hs.2,mem_univ _⟩
  have hreg := reg (β s) hs.2 a
  refine ⟨hreg.1,?_⟩
  intro i hi
  have hi' : d (β s,a) ∈ (C i).source := hi
  obtain ⟨h₁,h₂,h₃⟩ := hreg.2 i hi'
  have inv := inverseInProjectionChart d (C i) (pr i) hd hi' h₂ h₃
  refine ⟨h₁,?_,?_⟩
  · apply h₂.congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.tendsto.eventually
      (β.open_target.eventually_mem (β.map_source hs.1))] with p hp
    change C i (d (β (β.symm p.1),(chartAt E a).symm p.2)) =
      C i (d (p.1,(chartAt E a).symm p.2))
    rw [β.right_inv hp]
  · apply inv.congr_of_eventuallyEq
    have lim : Tendsto (C i).symm (𝓝 (C i (d (β s,a)))) (𝓝 (d (β s,a))) := by
      have hl := ((C i).symm.continuousAt ((C i).map_source hi')).tendsto
      rw [(C i).left_inv hi'] at hl
      exact hl
    filter_upwards [lim.eventually (d.open_target.eventually_mem (d.map_source hd))]
      with p hp
    exact Prod.ext (β.right_inv (inside _ hp)) rfl

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end
