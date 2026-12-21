import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FunProp
import NonlinearBKNMorphism.Geometry.Mabuchi.ClosedAutomorphismSubgroupInDiff
import NonlinearBKNMorphism.Geometry.Mabuchi.HolomorphicJetLimits

/-!
Li–Sheng, arXiv:2602.13838v3, proof of Lemma 5.26, line 2205.
Compact-open convergence of holomorphic maps gives smooth convergence
in the project's preferred complex charts. Each compact chart test is
obtained from pointwise joint convergence by a finite subcover.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.ClosedAutomorphismSubgroupInDiff
open ComplexFiberBundle.Geometry.Mabuchi.HolomorphicJetLimits

namespace ComplexFiberBundle.Geometry.Mabuchi.HolomorphicChartLimits

set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u w

lemma varyingEvaluation {I : Type*} {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {l : Filter I} {G : I → C(X,X)} {g : C(X,X)}
    {a : I → X} {x : X} (hG : Tendsto G l (𝓝 g))
    (ha : Tendsto a l (𝓝 x)) : Tendsto (fun i => G i (a i)) l (𝓝 (g x)) := by
  have he : Continuous (fun p : C(X,X) × X => p.1 p.2) := by fun_prop
  exact (he.tendsto (g,x)).comp (nhdsPair hG ha)

lemma inverseLimit {I : Type*} {X : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {l : Filter I} [l.NeBot] {G H : I → C(X,X)} {g h : C(X,X)}
    (hG : Tendsto G l (𝓝 g)) (hH : Tendsto H l (𝓝 h))
    (hinv : ∀ i x, G i (H i x) = x) : ∀ x, g (h x) = x := by
  intro x
  have ht : Tendsto (fun i => G i (H i x)) l (𝓝 (g (h x))) :=
    varyingEvaluation hG (varyingEvaluation hH tendsto_const_nhds)
  have he : (fun i => G i (H i x)) = fun _ : I => x :=
    funext fun i => hinv i x
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma holomorphicChart (Y : ComplexManifold.{u})
    (f : Y.carrier → Y.carrier)
    (hf : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) f)
    (p q : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target)
    (hq : f ((chartAt Y.model p).symm z) ∈ (chartAt Y.model q).source) :
    DifferentiableAt ℂ (inCharts Y p q f) z := by
  letI : IsManifold 𝓘(ℂ,Y.model) ⊤ Y.carrier := Y.smoothAtlas
  have hi : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun w : Y.model => (chartAt Y.model p).symm w) z :=
    mdifferentiableAt_atlas_symm (I := 𝓘(ℂ,Y.model))
      (ChartedSpace.chart_mem_atlas p) hz
  have ho : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun y : Y.carrier => chartAt Y.model q y)
      (f ((chartAt Y.model p).symm z)) :=
    mdifferentiableAt_atlas (I := 𝓘(ℂ,Y.model))
      (ChartedSpace.chart_mem_atlas q) hq
  exact (ho.comp z ((hf _).comp z hi)).differentiableAt

/-- The output chart is fixed on an eventual product neighborhood before
applying the holomorphic derivative convergence theorem. -/
lemma chartJets (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    {I : Type w} {l : Filter I} [l.NeBot]
    {G : I → C(Y.carrier,Y.carrier)} {g : C(Y.carrier,Y.carrier)}
    (hG : Tendsto G l (𝓝 g))
    (hhol : ∀ i, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (G i))
    (p q : Y.carrier) (z : Y.model) (hz : z ∈ (chartAt Y.model p).target)
    (hq : g ((chartAt Y.model p).symm z) ∈ (chartAt Y.model q).source) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ContDiffAt ℝ ∞ (inCharts Y p q g) z ∧
    Tendsto (fun t : I × Y.model => fderiv ℝ (inCharts Y p q (G t.1)) t.2)
      (l ×ˢ 𝓝 z) (𝓝 (fderiv ℝ (inCharts Y p q g) z)) ∧
    ∀ n : ℕ, Tendsto (fun t : I × Y.model =>
      iteratedFDeriv ℝ n (inCharts Y p q (G t.1)) t.2)
      (l ×ˢ 𝓝 z) (𝓝 (iteratedFDeriv ℝ n (inCharts Y p q g) z)) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  let a := chartAt Y.model p
  let b := chartAt Y.model q
  let H : I → Y.model → Y.model := fun i => inCharts Y p q (G i)
  let f : Y.model → Y.model := inCharts Y p q g
  have ha : ContinuousAt a.symm z :=
    a.continuousOn_symm.continuousAt (a.open_target.mem_nhds hz)
  have he : Tendsto (fun t : I × Y.model => G t.1 (a.symm t.2))
      (l ×ˢ 𝓝 z) (𝓝 (g (a.symm z))) :=
    varyingEvaluation (hG.comp tendsto_fst) (ha.tendsto.comp tendsto_snd)
  have hgood : {t : I × Y.model | G t.1 (a.symm t.2) ∈ b.source} ∈ l ×ˢ 𝓝 z :=
    he (b.open_source.mem_nhds hq)
  obtain ⟨A,hA,B,hB,hAB⟩ := mem_prod_iff.mp hgood
  have htarget : {w : Y.model | g (a.symm w) ∈ b.source} ∈ 𝓝 z :=
    ((g.continuous.tendsto (a.symm z)).comp ha.tendsto)
      (b.open_source.mem_nhds hq)
  let V := (B ∩ a.target) ∩ {w : Y.model | g (a.symm w) ∈ b.source}
  let U := interior V
  have hU : IsOpen U := isOpen_interior
  have hzU : z ∈ U := mem_interior_iff_mem_nhds.mpr
    (inter_mem (inter_mem hB (a.open_target.mem_nhds hz)) htarget)
  have hd : ∀ᶠ i in l, ∀ w ∈ U, DifferentiableAt ℂ (H i) w := by
    filter_upwards [hA] with i hi w hw
    have hw' : w ∈ V := interior_subset hw
    have hout : G i (a.symm w) ∈ b.source :=
      hAB (show (i,w) ∈ A ×ˢ B from ⟨hi,hw'.1.1⟩)
    exact holomorphicChart Y (G i) (hhol i) p q w hw'.1.2 hout
  have hj : Joint l U H f := by
    intro w hw
    have hw' : w ∈ V := interior_subset hw
    have hin : ContinuousAt a.symm w :=
      a.continuousOn_symm.continuousAt (a.open_target.mem_nhds hw'.1.2)
    have hev : Tendsto (fun t : I × Y.model => G t.1 (a.symm t.2))
        (l ×ˢ 𝓝 w) (𝓝 (g (a.symm w))) :=
      varyingEvaluation (hG.comp tendsto_fst) (hin.tendsto.comp tendsto_snd)
    exact (b.continuousOn.continuousAt (b.open_source.mem_nhds hw'.2)).tendsto.comp hev
  exact realJetLimit hU hj hd z hzU

lemma smoothLimit (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    {I : Type w} {l : Filter I} [l.NeBot]
    {G : I → C(Y.carrier,Y.carrier)} {g : C(Y.carrier,Y.carrier)}
    (hG : Tendsto G l (𝓝 g))
    (hhol : ∀ i, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (G i)) :
    letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
    ContMDiff 𝓘(ℝ,Y.model) 𝓘(ℝ,Y.model) ∞ (fun x => g x) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  refine fun x => ?_
  let a := chartAt Y.model x
  have hx : x ∈ a.source := mem_chart_source Y.model x
  have hz : a x ∈ a.target := a.map_source hx
  have hq : g (a.symm (a x)) ∈ (chartAt Y.model (g x)).source := by
    rw [a.left_inv hx]
    exact mem_chart_source Y.model (g x)
  have hc := (chartJets Y hG hhol x (g x) (a x) hz hq).1
  exact contMDiffAt_iff.mpr ⟨g.continuous.continuousAt,hc.contDiffWithinAt⟩

private lemma eventuallyThroughoutCompact {I : Type*} {X : Type*}
    [TopologicalSpace X] {l : Filter I} {K : Set X}
    (hK : IsCompact K) {P : I → X → Prop}
    (h : ∀ x ∈ K, ∀ᶠ t in l ×ˢ 𝓝 x, P t.1 t.2) :
    ∀ᶠ i in l, ∀ x ∈ K, P i x := by
  classical
  have hloc : ∀ x ∈ K, ∃ A : Set I, A ∈ l ∧ ∃ V : Set X,
      V ∈ 𝓝 x ∧ ∀ i ∈ A, ∀ y ∈ V, P i y := by
    intro x hx
    obtain ⟨A,hA,V,hV,hAV⟩ := mem_prod_iff.mp (h x hx)
    refine ⟨A,hA,V,hV,?_⟩
    intro i hi y hy
    exact hAV (show (i,y) ∈ A ×ˢ V from ⟨hi,hy⟩)
  choose! A hA V hV hAV using hloc
  obtain ⟨t,ht,hcover⟩ := hK.elim_nhds_subcover V hV
  have htk : ∀ x ∈ t, x ∈ K := by
    intro x hx
    apply ht
    exact hx
  have hall : ∀ᶠ i in l, ∀ x : ↥t, i ∈ A x := by
    apply Filter.eventually_all.mpr
    intro x
    exact hA x (htk x x.property)
  filter_upwards [hall] with i hi y hy
  obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (hcover hy)
  exact hAV x (htk x hx) i (hi ⟨x,hx⟩) y hxy

private lemma tendstoGenerated {I : Type*} {X : Type*}
    {l : Filter I} {F : I → X} {x : X} (S : Set (Set X))
    (h : ∀ V ∈ S, x ∈ V → ∀ᶠ i in l, F i ∈ V) :
    letI : TopologicalSpace X := TopologicalSpace.generateFrom S
    Tendsto F l (𝓝 x) := by
  letI : TopologicalSpace X := TopologicalSpace.generateFrom S
  have opened (V : Set X) (hV : TopologicalSpace.GenerateOpen S V) :
      x ∈ V → ∀ᶠ i in l, F i ∈ V := by
    induction hV with
    | basic V hV => exact h V hV
    | univ =>
        intro _
        exact Eventually.of_forall fun _ => Set.mem_univ _
    | inter A B _ _ ihA ihB =>
        intro hx
        exact (ihA hx.1).and (ihB hx.2)
    | sUnion T _ ih =>
        rintro ⟨V,hVT,hx⟩
        exact (ih V hVT hx).mono fun i hi => ⟨V,hVT,hi⟩
  change Tendsto F l (𝓝 x)
  intro V hV
  obtain ⟨U,hUV,hU,hx⟩ := _root_.mem_nhds_iff.mp hV
  change ∀ᶠ i in l, F i ∈ V
  exact (opened U hU hx).mono fun _ hi => hUV hi

private lemma chartTestLimit {I : Type*} {Y : ComplexManifold.{u}}
    {l : Filter I} {d : I → Diffeos Y} {g : Diffeos Y}
    {F : Type*} [TopologicalSpace F]
    {q : Y.carrier} {K : Set Y.carrier}
    {T : Diffeos Y → Y.carrier → F} {W : Set (Diffeos Y)}
    (hK : IsCompact K) (hW : ChartTest Y q K T W) (hg : g ∈ W)
    (he : ∀ x ∈ K, g.val x ∈ (chartAt Y.model q).source →
      (∀ᶠ p in l ×ˢ 𝓝 x, (d p.1).val p.2 ∈ (chartAt Y.model q).source) ∧
      Tendsto (fun p : I × Y.carrier => T (d p.1) p.2)
        (l ×ˢ 𝓝 x) (𝓝 (T g x))) :
    ∀ᶠ i in l, d i ∈ W := by
  obtain ⟨V,hV,rfl⟩ := hW
  refine eventuallyThroughoutCompact (l := l) (P := fun i x =>
    (d i).val x ∈ (chartAt Y.model q).source ∧ T (d i) x ∈ V) hK ?_
  intro x hx
  obtain ⟨hq,hv⟩ := hg x hx
  obtain ⟨ha,hb⟩ := he x hx hq
  exact ha.and (hb (hV.mem_nhds hv))

/-- Compact-open convergence along holomorphic transformations implies
convergence in the smooth topology on the diffeomorphism group. -/
theorem smoothTendsto (Y : ComplexManifold.{u}) [CompactSpace Y.carrier]
    {I : Type w} {l : Filter I} [l.NeBot]
    (d : I → Diffeos Y) (g : Diffeos Y)
    (hd : ∀ i, MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model)
      (fun x : Y.carrier => (d i).val x))
    (hg : Continuous (fun x : Y.carrier => g.val x))
    (hlim : Tendsto (fun i => (⟨(d i).val,(hd i).continuous⟩ : C(Y.carrier,Y.carrier)))
      l (𝓝 (⟨g.val,hg⟩ : C(Y.carrier,Y.carrier)))) :
    letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
    Tendsto d l (𝓝 g) := by
  letI : NormedSpace ℝ Y.model := NormedSpace.restrictScalars ℝ ℂ Y.model
  letI : TopologicalSpace (Diffeos Y) := smoothTopology Y
  let H : I → C(Y.carrier,Y.carrier) := fun i => ⟨(d i).val,(hd i).continuous⟩
  let f : C(Y.carrier,Y.carrier) := ⟨g.val,hg⟩
  have hH : Tendsto H l (𝓝 f) := hlim
  have eval (x : Y.carrier) : Tendsto
      (fun t : I × Y.carrier => (d t.1).val t.2)
      (l ×ˢ 𝓝 x) (𝓝 (g.val x)) :=
    varyingEvaluation (hH.comp tendsto_fst) tendsto_snd
  refine tendstoGenerated (F := d) (x := g) (l := l) (smoothGenerators Y) ?_
  intro W hW hgW
  obtain ⟨p,q,K,hK,hp,htests⟩ := hW
  let a := chartAt Y.model p
  let b := chartAt Y.model q
  have inside (x : Y.carrier) (hq : g.val x ∈ b.source) :
      ∀ᶠ t in l ×ˢ 𝓝 x, (d t.1).val t.2 ∈ b.source :=
    eval x (b.open_source.mem_nhds hq)
  have changeChart (x : Y.carrier) (hx : x ∈ K) :
      Tendsto (fun t : I × Y.carrier => (t.1,a t.2))
        (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (a x)) :=
    filterPair tendsto_fst ((a.continuousOn.continuousAt
      (a.open_source.mem_nhds (hp hx))).tendsto.comp tendsto_snd)
  have jets (x : Y.carrier) (hx : x ∈ K) (hq : g.val x ∈ b.source) :=
    chartJets Y hH hd p q (a x) (a.map_source (hp hx))
      (by
        change g.val (a.symm (a x)) ∈ b.source
        rw [a.left_inv (hp hx)]
        exact hq)
  rcases htests with h1 | h0 | ⟨n,hn⟩
  · refine chartTestLimit (d := d) (l := l) hK h1 hgW ?_
    intro x hx hq
    exact ⟨inside x hq,(jets x hx hq).2.1.comp (changeChart x hx)⟩
  · refine chartTestLimit (d := d) (l := l) hK h0 hgW ?_
    intro x hx hq
    exact ⟨inside x hq,
      (b.continuousOn.continuousAt (b.open_source.mem_nhds hq)).tendsto.comp (eval x)⟩
  · have orderTest (m : ℕ)
        (ht : ChartTest Y q K
          (fun e z => iteratedFDeriv ℝ m (inCharts Y p q e.val)
            (chartAt Y.model p z)) W) :
        ∀ᶠ i in l, d i ∈ W := by
      refine chartTestLimit (d := d) (l := l) (g := g) hK ht hgW ?_
      intro x hx hq
      have hj := (jets x hx hq).2.2 m
      have hc := hj.comp (changeChart x hx)
      exact ⟨inside x hq,hc⟩
    exact orderTest (n + 2) hn

end ComplexFiberBundle.Geometry.Mabuchi.HolomorphicChartLimits

end