import ComplexFiberBundle.Geometry.HolomorphicConnections.HolomorphicProductOverBase
import ComplexFiberBundle.Geometry.HolomorphicConnections.RadialAmbientProducts

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open ComplexFiberBundle.Geometry.ParallelTransport (FiberAt)
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {X S : Type u} [TopologicalSpace X] {f : X → S} {s : S}
  {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]

/- Li–Sheng, Proposition 2.24, final implication. Restrict projection
charts to the actual reference fiber used by radialAmbientProducts.
The chart centers can vary with the point. The comparison with the
vertical complex structure of the transport connection remains separate. -/

def levelPoint (c : OpenPartialHomeomorph X (B × E)) (t : B)
    (a : FiberAt f s) (w : E) : FiberAt f s :=
  if h : f (c.symm (t,w)) = s then ⟨c.symm (t,w),h⟩ else a

lemma levelPoint_val (c : OpenPartialHomeomorph X (B × E)) (t : B)
    (a : FiberAt f s)
    (level : ∀ x ∈ c.source, f x = s ↔ (c x).1 = t)
    {w : E} (hw : (t,w) ∈ c.target) :
    (levelPoint c t a w).val = c.symm (t,w) := by
  have h : f (c.symm (t,w)) = s :=
    (level _ (c.map_target hw)).mpr (congrArg Prod.fst (c.right_inv hw))
  unfold levelPoint
  rw [dif_pos h]

/-- The inverse is defined everywhere using the chart center outside
its valid slice. On the open target it is the actual inverse chart. -/
def levelChart (c : OpenPartialHomeomorph X (B × E)) (t : B)
    (a : FiberAt f s)
    (level : ∀ x ∈ c.source, f x = s ↔ (c x).1 = t) :
    OpenPartialHomeomorph (FiberAt f s) E where
  toFun := fun y => (c y.val).2
  invFun := levelPoint c t a
  source := (fun y : FiberAt f s => y.val) ⁻¹' c.source
  target := (fun w : E => (t,w)) ⁻¹' c.target
  map_source' := by
    intro y hy
    have hp : (t,(c y.val).2) = c y.val :=
      Prod.ext ((level y.val hy).mp y.property).symm rfl
    change (t,(c y.val).2) ∈ c.target
    rw [hp]
    exact c.map_source hy
  map_target' := by
    intro w hw
    change (levelPoint c t a w).val ∈ c.source
    rw [levelPoint_val c t a level hw]
    exact c.map_target hw
  left_inv' := by
    intro y hy
    have hp : (t,(c y.val).2) = c y.val :=
      Prod.ext ((level y.val hy).mp y.property).symm rfl
    have ht : (t,(c y.val).2) ∈ c.target := by
      rw [hp]
      exact c.map_source hy
    apply Subtype.ext
    change (levelPoint c t a (c y.val).2).val = y.val
    rw [levelPoint_val c t a level ht,hp,c.left_inv hy]
  right_inv' := by
    intro w hw
    change (c (levelPoint c t a w).val).2 = w
    rw [levelPoint_val c t a level hw,c.right_inv hw]
  open_source := c.open_source.preimage continuous_subtype_val
  open_target := c.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := by
    intro y hy
    have h : ContinuousAt (fun y : FiberAt f s => c y.val) y :=
      (c.continuousAt hy).comp (f := fun y : FiberAt f s => y.val)
        continuous_subtype_val.continuousAt
    exact h.snd.continuousWithinAt
  continuousOn_invFun := by
    intro w hw
    have j : ContinuousAt (fun z : E => (t,z)) w :=
      continuousAt_const.prodMk continuousAt_id
    have h : ContinuousAt (fun z : E => c.symm (t,z)) w :=
      (c.symm.continuousAt hw).comp (f := fun z : E => (t,z)) j
    have hv : ContinuousAt (fun z => (levelPoint c t a z).val) w := by
      apply h.congr_of_eventuallyEq
      filter_upwards [j.tendsto.eventually (c.open_target.eventually_mem hw)] with z hz
      exact levelPoint_val c t a level hz
    have hc : ContinuousAt (levelPoint c t a) w := by
      rw [ContinuousAt,nhds_subtype_eq_comap,tendsto_comap_iff]
      exact hv
    exact hc.continuousWithinAt

def levelSpace (c : FiberAt f s → OpenPartialHomeomorph X (B × E))
    (t : FiberAt f s → B)
    (center : ∀ a, a.val ∈ (c a).source)
    (level : ∀ a, ∀ x ∈ (c a).source, f x = s ↔ (c a x).1 = t a) :
    ChartedSpace E (FiberAt f s) where
  atlas := Set.range (fun a => levelChart (c a) (t a) a (level a))
  chartAt := fun a => levelChart (c a) (t a) a (level a)
  mem_chart_source := center
  chart_mem_atlas := fun a => ⟨a,rfl⟩

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open ComplexFiberBundle.Geometry.ParallelTransport (FiberAt)
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

variable {X S : Type u} [TopologicalSpace X] {f : X → S} {s : S}
  {B E : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ B] [FiniteDimensional ℂ E]

/-- Jointly holomorphic changes of projection coordinates induce the
complex atlas on the level set needed by the compact normalization
argument in Proposition 2.24. -/
theorem levelSpaceComplex
    (c : FiberAt f s → OpenPartialHomeomorph X (B × E))
    (t : FiberAt f s → B)
    (center : ∀ a, a.val ∈ (c a).source)
    (level : ∀ a, ∀ x ∈ (c a).source, f x = s ↔ (c a x).1 = t a)
    (reg : ∀ i j x, x ∈ (c i).source → x ∈ (c j).source →
      DifferentiableAt ℂ (fun p => (c j ((c i).symm p)).2) (c i x)) :
    letI := levelSpace c t center level
    ComplexAtlas E (FiberAt f s) := by
  letI := levelSpace c t center level
  letI := FiniteDimensional.completeSpace ℂ E
  intro i j x hi hj
  have xi : x.val ∈ (c i).source := hi
  have xj : x.val ∈ (c j).source := hj
  let g := fun p : B × E => (c j ((c i).symm p)).2
  let U := (c i).target ∩ (c i).symm ⁻¹' (c j).source
  have ou : IsOpen U := (c i).symm.isOpen_inter_preimage (c j).open_source
  have mem : c i x.val ∈ U := by
    refine ⟨(c i).map_source xi,?_⟩
    change (c i).symm (c i x.val) ∈ (c j).source
    rw [(c i).left_inv xi]
    exact xj
  have dg : DifferentiableOn ℂ g U := by
    intro p hp
    have d := reg i j ((c i).symm p) ((c i).map_target hp.1) hp.2
    rw [(c i).right_inv hp.1] at d
    exact d.differentiableWithinAt
  have cg : ContDiffAt ℂ ∞ g (c i x.val) :=
    (differentiableOn_contDiffOn_complex ou dg).contDiffAt (ou.mem_nhds mem)
  have pair : (t i,chartAt E i x) = c i x.val :=
    Prod.ext ((level i x.val xi).mp x.property).symm rfl
  have cg' : ContDiffAt ℂ ∞ g (t i,chartAt E i x) := by
    rw [pair]
    exact cg
  have sl : ContDiffAt ℂ ∞ (fun w : E => (t i,w)) (chartAt E i x) :=
    contDiffAt_const.prodMk contDiffAt_id
  apply (cg'.comp (chartAt E i x) sl).congr_of_eventuallyEq
  filter_upwards [(chartAt E i).open_target.eventually_mem
    ((chartAt E i).map_source hi)] with w hw
  change (c j (levelPoint (c i) (t i) i w).val).2 =
    (c j ((c i).symm (t i,w))).2
  rw [levelPoint_val (c i) (t i) i (level i) hw]

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end

noncomputable section

open Filter Set
open scoped Classical Topology Manifold ContDiff
open NzLean.HolomorphicConnections.RealBundleTransport
open ComplexFiberBundle.Geometry.ParallelTransport
open ComplexFiberBundle.Geometry.ParallelTransport.Intrinsic
open NonlinearHodge.PaperGeometry MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

universe u

/- Li–Sheng, Proposition 2.24, final implication. Compare the intrinsic
vertical differential of Lemma 3.15 with the ordinary complex derivative
in projection coordinates. The comparison uses actual level sets and
real ambient extensions. Constructing the projection charts and comparing
the connection models remain separate steps. -/

section LevelMaps

variable {X S : Type u} [TopologicalSpace X] {f : X → S} {s t l : S}
  {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace (B × E) X]

def SmoothLevelAt (c : OpenPartialHomeomorph X (B × E)) (r : B)
    (p : FiberAt f s) : Prop :=
  p.val ∈ c.source ∧
  (∀ x ∈ c.source, f x = s ↔ (c x).1 = r) ∧
  ContDiffAt ℝ ∞ (fun z => c ((chartAt (B × E) p.val).symm z))
    (chartAt (B × E) p.val p.val) ∧
  ContDiffAt ℝ ∞ (fun z => chartAt (B × E) p.val (c.symm z)) (c p.val)

def levelMap (c : OpenPartialHomeomorph X (B × E)) (r : B)
    (p : FiberAt f s) (d : OpenPartialHomeomorph X (B × E))
    (F : FiberAt f s → FiberAt f t) (w : E) : E :=
  (d (F (levelPoint c r p w)).val).2

variable {c d e : OpenPartialHomeomorph X (B × E)} {r q u₀ : B}
  {p : FiberAt f s} {F : FiberAt f s → FiberAt f t}
  {G : FiberAt f t → FiberAt f l}

lemma levelPoint_return (hc : SmoothLevelAt c r p) (y : FiberAt f s)
    (hy : y.val ∈ c.source) : levelPoint c r p (c y.val).2 = y := by
  have pair : (r,(c y.val).2) = c y.val :=
    Prod.ext ((hc.2.1 y.val hy).mp y.property).symm rfl
  have ht : (r,(c y.val).2) ∈ c.target := by
    rw [pair]
    exact c.map_source hy
  apply Subtype.ext
  rw [levelPoint_val c r p hc.2.1 ht,pair,c.left_inv hy]

lemma levelPoint_limit (hc : SmoothLevelAt c r p) :
    Tendsto (levelPoint c r p) (𝓝 (c p.val).2) (𝓝 p) := by
  have pair : (r,(c p.val).2) = c p.val :=
    Prod.ext ((hc.2.1 p.val hc.1).mp p.property).symm rfl
  have sl : Tendsto (fun w : E => (r,w)) (𝓝 (c p.val).2) (𝓝 (c p.val)) := by
    rw [← pair]
    exact continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  have ht := c.map_source hc.1
  have hl := (c.symm.continuousAt ht).tendsto.comp sl
  rw [c.left_inv hc.1] at hl
  apply tendsto_subtype_rng.mpr
  apply hl.congr'
  filter_upwards [sl.eventually (c.open_target.eventually_mem ht)] with w hw
  exact (levelPoint_val c r p hc.2.1 hw).symm

lemma levelMapSmooth (hc : SmoothLevelAt c r p) (hd : SmoothLevelAt d q (F p))
    (hf : SmoothFiberMap (B × E) F) :
    ContinuousAt F p ∧ ContDiffAt ℝ ∞ (levelMap c r p d F) (c p.val).2 := by
  let a := chartAt (B × E) p.val
  let b := chartAt (B × E) (F p).val
  obtain ⟨H,hH,he⟩ := hf p
  have eq : ∀ᶠ y in 𝓝 p, (F y).val ∈ b.source ∧ b (F y).val = H (a y.val) := he
  have hv : H (a p.val) = b (F p).val := eq.self_of_nhds.2.symm
  have ca : ContinuousAt (fun y : FiberAt f s => a y.val) p :=
    (a.continuousAt (mem_chart_source (B × E) p.val)).comp
      (f := fun y : FiberAt f s => y.val) continuous_subtype_val.continuousAt
  have cf : ContinuousAt F p := by
    have lim : Tendsto (fun y : FiberAt f s => H (a y.val)) (𝓝 p)
        (𝓝 (b (F p).val)) := by
      rw [← hv]
      exact hH.continuousAt.tendsto.comp ca.tendsto
    have hl := (b.symm.continuousAt (b.map_source
      (mem_chart_source (B × E) (F p).val))).tendsto.comp lim
    rw [b.left_inv (mem_chart_source (B × E) (F p).val)] at hl
    change Tendsto F (𝓝 p) (𝓝 (F p))
    apply tendsto_subtype_rng.mpr
    apply hl.congr'
    filter_upwards [eq] with y hy
    change b.symm (H (a y.val)) = (F y).val
    rw [← hy.2,b.left_inv hy.1]
  refine ⟨cf,?_⟩
  let J := fun w => a (levelPoint c r p w).val
  have pair : (r,(c p.val).2) = c p.val :=
    Prod.ext ((hc.2.1 p.val hc.1).mp p.property).symm rfl
  have sl : ContDiffAt ℝ ∞ (fun w : E => (r,w)) (c p.val).2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have dc : ContDiffAt ℝ ∞ (fun z => a (c.symm z)) (r,(c p.val).2) := by
    rw [pair]
    exact hc.2.2.2
  have ht : (r,(c p.val).2) ∈ c.target := by
    rw [pair]
    exact c.map_source hc.1
  have dj : ContDiffAt ℝ ∞ J (c p.val).2 := by
    apply (dc.comp _ sl).congr_of_eventuallyEq
    filter_upwards [sl.continuousAt.tendsto.eventually
      (c.open_target.eventually_mem ht)] with w hw
    exact congrArg a (levelPoint_val c r p hc.2.1 hw)
  have jv : J (c p.val).2 = a p.val := by
    unfold J
    rw [levelPoint_return hc p hc.1]
  have dh : ContDiffAt ℝ ∞ H (J (c p.val).2) := by
    rw [jv]
    exact hH
  have dd : ContDiffAt ℝ ∞ (fun z => (d (b.symm z)).2) (H (J (c p.val).2)) := by
    rw [jv,hv]
    exact hd.2.2.1.snd
  apply (dd.comp (f := H ∘ J) (c p.val).2
    (dh.comp (c p.val).2 dj)).congr_of_eventuallyEq
  filter_upwards [(levelPoint_limit hc).eventually eq] with w hw
  let y := levelPoint c r p w
  change (d (F y).val).2 = (d (b.symm (H (a y.val)))).2
  have hy : b (F y).val = H (a y.val) := hw.2
  rw [← hy,b.left_inv hw.1]

lemma levelMapChain (hc : SmoothLevelAt c r p) (hd : SmoothLevelAt d q (F p))
    (he : SmoothLevelAt e u₀ (G (F p)))
    (hf : SmoothFiberMap (B × E) F) (hg : SmoothFiberMap (B × E) G) (v : E) :
    fderiv ℝ (levelMap d q (F p) e G) (d (F p).val).2
      (fderiv ℝ (levelMap c r p d F) (c p.val).2 v) =
      fderiv ℝ (levelMap c r p e (G ∘ F)) (c p.val).2 v := by
  obtain ⟨cf,df⟩ := levelMapSmooth hc hd hf
  have dg := (levelMapSmooth hd he hg).2
  have val : levelMap c r p d F (c p.val).2 = (d (F p).val).2 := by
    unfold levelMap
    rw [levelPoint_return hc p hc.1]
  have dg' : DifferentiableAt ℝ (levelMap d q (F p) e G)
      (levelMap c r p d F (c p.val).2) := by
    rw [val]
    exact dg.differentiableAt (by simp)
  have lim : Tendsto (fun w => (F (levelPoint c r p w)).val)
      (𝓝 (c p.val).2) (𝓝 (F p).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (cf.tendsto.comp (levelPoint_limit hc))
  have eq : levelMap c r p e (G ∘ F) =ᶠ[𝓝 (c p.val).2]
      levelMap d q (F p) e G ∘ levelMap c r p d F := by
    filter_upwards [lim.eventually (d.open_source.eventually_mem hd.1)] with w hw
    simp only [levelMap,Function.comp_apply,
      levelPoint_return hd (F (levelPoint c r p w)) hw]
  have h := (dg'.hasFDerivAt.comp _ (df.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq eq
  have h' := h.fderiv
  rw [val] at h'
  exact DFunLike.congr_fun h'.symm v

lemma smoothFiberIdentity (B E : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace (B × E) X] :
    SmoothFiberMap (B × E) (f := f) (s := s) (t := s) id := by
  intro x
  refine ⟨id,contDiffAt_id,?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually
    ((chartAt (B × E) x.val).open_source.eventually_mem
      (mem_chart_source (B × E) x.val))] with y hy
  exact ⟨hy,rfl⟩

lemma levelMapIdentity (hc : SmoothLevelAt c r p) (v : E) :
    fderiv ℝ (levelMap c r p c (id : FiberAt f s → FiberAt f s)) (c p.val).2 v = v := by
  have pair : (r,(c p.val).2) = c p.val :=
    Prod.ext ((hc.2.1 p.val hc.1).mp p.property).symm rfl
  have ht : (r,(c p.val).2) ∈ c.target := by
    rw [pair]
    exact c.map_source hc.1
  have sl : ContinuousAt (fun w : E => (r,w)) (c p.val).2 :=
    continuousAt_const.prodMk continuousAt_id
  have eq : levelMap c r p c (id : FiberAt f s → FiberAt f s) =ᶠ[𝓝 (c p.val).2] id := by
    filter_upwards [sl.tendsto.eventually (c.open_target.eventually_mem ht)] with w hw
    change (c (levelPoint c r p w).val).2 = w
    rw [levelPoint_val c r p hc.2.1 hw,c.right_inv hw]
  rw [eq.fderiv_eq,fderiv_id]
  rfl

end LevelMaps

variable {n m : ℕ} {X S Y : Type u}
  [TopologicalSpace X] [T2Space X] [ChartedSpace (TotalModel n m) X]
  [IsManifold 𝓘(ℝ,TotalModel n m) ∞ X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace (Coord n) S]
  [IsManifold 𝓘(ℂ,Coord n) 1 S]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (Coord m) Y]
  [IsManifold 𝓘(ℝ,Coord m) ∞ Y]
  {f : X → S} {s t : S}

lemma transportLevelAt (P : ComplexBundle n m Y f) (i : S × Y)
    (p : FiberAt f s) (hi : p.val ∈ (P.chart i).source) :
    SmoothLevelAt (P.chart i) (chartAt (Coord n) i.1 s) p := by
  have hs : s ∈ P.patch i.1 := p.property ▸ ((P.chart_source i p.val).mp hi).1
  exact ⟨hi,fiber_iff_fixedBaseCoordinate P i hs,P.smooth_coordinates i p.val hi⟩

/-- In a projection chart the derivative from the complex slice to the
real bundle chart intertwines multiplication by I with the prescribed
vertical J. This one direction suffices at both ends of the map. -/
theorem levelMapHolomorphic (P : ComplexBundle n m Y f)
    {F : FiberAt f s → FiberAt f t} (hf : FiberHolomorphic P F)
    (p : FiberAt f s) (c d : OpenPartialHomeomorph X (TotalModel n m))
    (r q : Coord n) (hc : SmoothLevelAt c r p) (hd : SmoothLevelAt d q (F p))
    (i j : S × Y) (hi : p.val ∈ (P.chart i).source)
    (hj : (F p).val ∈ (P.chart j).source)
    (src : ∀ v, fderiv ℝ (levelMap c r p (P.chart i) id) (c p.val).2 (Complex.I • v) =
      P.J i (P.chart i p.val) (fderiv ℝ (levelMap c r p (P.chart i) id) (c p.val).2 v))
    (tgt : ∀ v, fderiv ℝ (levelMap d q (F p) (P.chart j) id) (d (F p).val).2 (Complex.I • v) =
      P.J j (P.chart j (F p).val)
        (fderiv ℝ (levelMap d q (F p) (P.chart j) id) (d (F p).val).2 v)) :
    DifferentiableAt ℂ (levelMap c r p d F) (c p.val).2 := by
  have ci := transportLevelAt P i p hi
  have cj := transportLevelAt P j (F p) hj
  have is₀ := smoothFiberIdentity (f := f) (s := s) (Coord n) (Coord m)
  have it₀ := smoothFiberIdentity (f := f) (s := t) (Coord n) (Coord m)
  let A := fderiv ℝ (levelMap c r p (P.chart i) id) (c p.val).2
  let D := fderiv ℝ (levelMap d q (F p) (P.chart j) id) (d (F p).val).2
  let K := fderiv ℝ (levelMap (P.chart j) (chartAt (Coord n) j.1 t)
    (F p) d id) (P.chart j (F p).val).2
  let H := fderiv ℝ (levelMap (P.chart i) (chartAt (Coord n) i.1 s)
    p (P.chart j) F) (P.chart i p.val).2
  let W := fderiv ℝ (levelMap c r p d F) (c p.val).2
  have left (v : Coord m) : K (D v) = v :=
    (levelMapChain (F := id) (G := id) hd cj hd it₀ it₀ v).trans
      (levelMapIdentity hd v)
  have inj : Function.Injective D := fun v w h =>
    (left v).symm.trans ((congrArg K h).trans (left w))
  have changeD (v : Coord m) : D (W v) = H (A v) :=
    (levelMapChain (F := F) (G := id) hc hd cj hf.1 it₀ v).trans
      (levelMapChain (F := id) (G := F) hc ci cj is₀ hf.1 v).symm
  have preserve (v : Coord m) :
      P.J j (P.chart j (F p).val) (H v) = H (P.J i (P.chart i p.val) v) :=
    hf.2 p i j hi hj v
  apply differentiableAt_complex_of_real
    ((levelMapSmooth hc hd hf.1).2.differentiableAt (by simp))
  intro v
  change W (Complex.I • v) = Complex.I • W v
  apply inj
  calc
    D (W (Complex.I • v)) = H (A (Complex.I • v)) := changeD _
    _ = H (P.J i (P.chart i p.val) (A v)) := congrArg H (src v)
    _ = P.J j (P.chart j (F p).val) (H (A v)) := (preserve _).symm
    _ = P.J j (P.chart j (F p).val) (D (W v)) :=
      congrArg (P.J j (P.chart j (F p).val)) (changeD v).symm
    _ = D (Complex.I • W v) := (tgt _).symm

end ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent.ProductCharts

end
