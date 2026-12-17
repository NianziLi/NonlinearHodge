import ComplexFiberBundle.Algebra.LieGroups.RealFormDifferentialExtension
import ComplexFiberBundle.Algebra.LieGroups.LocalHolomorphicIntegration
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
Li–Sheng, arXiv:2602.13838v3, Associated bundles, Definition 2.34,
line 1051. This is the universal-cover integration step in `CentralQuotientHolomorphicExtension`.

We use identity charts throughout. The differential extension is taken
from RealFormDifferentialExtension. We check the left-invariant bracket
convention of LocalHolomorphicIntegration by differentiating the
translation identity for the two real homomorphisms.

The local integral on P pulls back along q. A primitive along a path
records its ordered products on all initial subintervals. The local
multiplication identity gives both uniqueness of these products and
the comparison across the small quadrilaterals of a homotopy.

For uniqueness we use the zero differential of the pointwise quotient
in place of exponential coordinates. The same argument on L gives the
local comparison needed along the based lift.
-/

namespace NzLean.Algebra.LiftedRealFormIntegration

noncomputable section

open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.LocalHolomorphicIntegration

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

section Neighborhoods

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

private lemma limitAt {f : X → Y} {x : X} {y : Y}
    (h : ContinuousAt f x) (e : f x = y) : Tendsto f (𝓝 x) (𝓝 y) := by
  rw [← e]
  exact h

private lemma fstLimit (x : X) (y : Y) :
    Tendsto (fun p : X × Y => p.1) (𝓝 (x,y)) (𝓝 x) :=
  continuous_fst.continuousAt

private lemma sndLimit (x : X) (y : Y) :
    Tendsto (fun p : X × Y => p.2) (𝓝 (x,y)) (𝓝 y) :=
  continuous_snd.continuousAt

private lemma pairLimit {f : X → Y} {g : X → Z} {x : X} {y : Y} {z : Z}
    (hf : Tendsto f (𝓝 x) (𝓝 y)) (hg : Tendsto g (𝓝 x) (𝓝 z)) :
    Tendsto (fun t => (f t,g t)) (𝓝 x) (𝓝 (y,z)) := by
  intro s hs
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp hs
  change (fun t : X => (f t,g t)) ⁻¹' s ∈ 𝓝 x
  have hfu : f ⁻¹' u ∈ 𝓝 x := hf hu
  have hgv : g ⁻¹' v ∈ 𝓝 x := hg hv
  exact Filter.mem_of_superset (inter_mem hfu hgv)
    (fun t ht => h (show (f t,g t) ∈ u ×ˢ v from ht))

private lemma diagonalLimit (x : X) :
    Tendsto (fun y : X => (y,y)) (𝓝 x) (𝓝 (x,x)) :=
  pairLimit tendsto_id tendsto_id

private lemma splitNeighborhood {x : X} {y : Y} {P : X × Y → Prop}
    (h : ∀ᶠ p in 𝓝 (x,y), P p) :
    ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝 y, P (u,v) := by
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hs] with u hu
  filter_upwards [ht] with v hv
  exact hst (show (u,v) ∈ s ×ˢ t from ⟨hu,hv⟩)

private lemma propagate [PreconnectedSpace X] (P : X → Prop) (a : X)
    (ha : P a) (h : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  let s := {x | P x}
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy => hy.mpr hx
  have hc : IsOpen sᶜ := isOpen_iff_mem_nhds.mpr fun x hx =>
    (h x).mono fun _ hy hpy => hx (hy.mp hpy)
  intro x
  by_contra hn
  have hu : (univ : Set X) ⊆ s ∪ sᶜ := fun y _ => Classical.em (y ∈ s)
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ s sᶜ ho hc hu
    ⟨a,mem_univ a,ha⟩ ⟨x,mem_univ x,hn⟩
  exact hz' hz

private lemma incrementLimit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {f : X → G} {x : X} (h : ContinuousAt f x) :
    Tendsto (fun y => (f x)⁻¹ * f y) (𝓝 x) (𝓝 (1 : G)) :=
  limitAt (continuousAt_const.mul h) (inv_mul_cancel _)

end Neighborhoods

/-- The based path and fixed-endpoint homotopy definition of simple
connectedness, written with the actual closed real unit interval. -/
def SimplyConnectedAtOne (G : Type*) [One G] [TopologicalSpace G] : Prop :=
  (∀ x : G, ∃ c : unitInterval → G, Continuous c ∧ c 0 = 1 ∧ c 1 = x) ∧
  ∀ c d : unitInterval → G, Continuous c → Continuous d →
    c 0 = 1 → d 0 = 1 → c 1 = d 1 →
    ∃ w : unitInterval × unitInterval → G, Continuous w ∧
      (∀ t, w (0,t) = c t) ∧ (∀ t, w (1,t) = d t) ∧
      (∀ r, w (r,0) = 1) ∧ (∀ r, w (r,1) = c 1)

private lemma pathPropagate {G : Type*} [One G] [TopologicalSpace G]
    (hs : SimplyConnectedAtOne G) (P : G → Prop) (ha : P 1)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, P y ↔ P x) : ∀ x, P x := by
  intro x
  obtain ⟨c,hc,h0,h1⟩ := hs.1 x
  have hp : P (c 0) := by rw [h0]; exact ha
  have hh (t : unitInterval) : ∀ᶠ u in 𝓝 t, P (c u) ↔ P (c t) :=
    (show Tendsto c (𝓝 t) (𝓝 (c t)) from hc.continuousAt).eventually (h (c t))
  rw [← h1]
  exact propagate (fun t => P (c t)) 0 hp hh 1

private lemma equalFromIncrements {G H : Type*} [One G] [TopologicalSpace G]
    [Group H] (hs : SimplyConnectedAtOne G) (a b : G → H)
    (h1 : a 1 = b 1)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, (a x)⁻¹ * a y = (b x)⁻¹ * b y) :
    ∀ x, a x = b x := by
  apply pathPropagate hs (fun x => a x = b x) h1
  intro x
  filter_upwards [h x] with y hy
  constructor
  · intro e
    rw [e] at hy
    have he := mul_right_cancel hy
    simpa only [inv_inv] using congrArg (fun z : H => z⁻¹) he
  · intro e
    rw [e] at hy
    exact mul_left_cancel hy

section Coordinates

variable (E : Type*) [TopologicalSpace E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]

private lemma decodePoint :
    (chartAt E (1 : G)).symm (unitCoord E G) = 1 :=
  (chartAt E (1 : G)).left_inv (mem_chart_source E (1 : G))

private lemma decodeLimit :
    Tendsto (chartAt E (1 : G)).symm (𝓝 (unitCoord E G)) (𝓝 (1 : G)) :=
  limitAt ((chartAt E (1 : G)).symm.continuousAt
    ((chartAt E (1 : G)).map_source (mem_chart_source E (1 : G))))
    (decodePoint E G)

private def productChart (z : E × E) : E :=
  chartAt E (1 : G) ((chartAt E (1 : G)).symm z.1 *
    (chartAt E (1 : G)).symm z.2)

private def shiftChart (z : E × E) : E :=
  chartAt E (1 : G) (((chartAt E (1 : G)).symm z.1)⁻¹ *
    (chartAt E (1 : G)).symm z.2)

private def actionChart (z : (E × E) × E) : E :=
  chartAt E (1 : G) ((chartAt E (1 : G)).symm z.1.1 *
    (chartAt E (1 : G)).symm z.2 * ((chartAt E (1 : G)).symm z.1.2)⁻¹)

private lemma productRight : ∀ᶠ x in 𝓝 (unitCoord E G),
    productChart E G (x,unitCoord E G) = x := by
  let e := chartAt E (1 : G)
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source E (1 : G)))]
    with x hx
  change e (e.symm x * e.symm (unitCoord E G)) = x
  rw [decodePoint E G,mul_one,e.right_inv hx]

private lemma productLeft : ∀ᶠ x in 𝓝 (unitCoord E G),
    productChart E G (unitCoord E G,x) = x := by
  let e := chartAt E (1 : G)
  filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source E (1 : G)))]
    with x hx
  change e (e.symm (unitCoord E G) * e.symm x) = x
  rw [decodePoint E G,one_mul,e.right_inv hx]

end Coordinates

section CoordinateMaps

variable (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [ChartedSpace E G] [ChartedSpace F H]

private lemma coordinatePoint (f : G → H) (h : f 1 = 1) :
    coordMap E F f (unitCoord E G) = unitCoord F H := by
  change chartAt F (1 : H) (f ((chartAt E (1 : G)).symm (unitCoord E G))) =
    chartAt F (1 : H) 1
  rw [decodePoint E G,h]

private lemma coordinateLimit (f : G → H) (hf : ContinuousAt f 1) (h : f 1 = 1) :
    Tendsto (coordMap E F f) (𝓝 (unitCoord E G)) (𝓝 (unitCoord F H)) := by
  have t : Tendsto (chartAt F (1 : H)) (𝓝 (1 : H)) (𝓝 (unitCoord F H)) :=
    (chartAt F (1 : H)).continuousAt (mem_chart_source F (1 : H))
  exact t.comp ((limitAt hf h).comp (decodeLimit E G))

private lemma cancelCoordinate (f : G → H) (hf : ContinuousAt f 1) (h : f 1 = 1) :
    ∀ᶠ z in 𝓝 (unitCoord E G),
      (chartAt F (1 : H)).symm (coordMap E F f z) =
        f ((chartAt E (1 : G)).symm z) := by
  let k := chartAt F (1 : H)
  have t := (limitAt hf h).comp (decodeLimit E G)
  filter_upwards [t (k.open_source.mem_nhds (mem_chart_source F (1 : H)))]
    with z hz
  exact k.left_inv hz

private lemma homProductGerm [IsTopologicalGroup G] (f : G →* H)
    (hf : Continuous f) :
    ∀ᶠ x in 𝓝 (unitCoord E G), ∀ᶠ y in 𝓝 (unitCoord E G),
      coordMap E F f (productChart E G (x,y)) =
        productChart F H (coordMap E F f x,coordMap E F f y) := by
  let a := unitCoord E G
  let e := chartAt E (1 : G)
  let k := chartAt F (1 : H)
  have t := ((decodeLimit E G).comp (fstLimit a a)).mul
    ((decodeLimit E G).comp (sndLimit a a))
  rw [one_mul] at t
  have hc := cancelCoordinate E F f hf.continuousAt (map_one f)
  refine splitNeighborhood (x := a) (y := a)
    (P := fun z : E × E => coordMap E F f (productChart E G z) =
      productChart F H (coordMap E F f z.1,coordMap E F f z.2)) ?_
  filter_upwards [t (e.open_source.mem_nhds (mem_chart_source E (1 : G))),
    (fstLimit a a).eventually hc,(sndLimit a a).eventually hc] with z hz h₁ h₂
  change k (f (e.symm (e (e.symm z.1 * e.symm z.2)))) =
    k (k.symm (coordMap E F f z.1) * k.symm (coordMap E F f z.2))
  change e.symm z.1 * e.symm z.2 ∈ e.source at hz
  change k.symm (coordMap E F f z.1) = f (e.symm z.1) at h₁
  change k.symm (coordMap E F f z.2) = f (e.symm z.2) at h₂
  rw [e.left_inv hz,h₁,h₂,map_mul]

end CoordinateMaps

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F V : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private lemma atPoint {f : E → F} {D : E →L[𝕜] F} {x y : E}
    (e : x = y) (h : HasFDerivAt f D y) : HasFDerivAt f D x := by
  rw [e]
  exact h

private lemma nearDiff {f : E → F} {x : E} (h : ContDiffAt 𝕜 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y := by
  have he : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 2 f y := by
    apply h.eventually
    all_goals decide
  exact he.mono fun _ hy => hy.differentiableAt (by decide)

private lemma derivativeDiff {f : E → F} {x : E} (h : ContDiffAt 𝕜 2 f x) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) x := by
  have hs : ContDiffAt 𝕜 2 (fun z : E × E => z.2) (x,x) := contDiffAt_snd
  have h₀ : ContDiffAt 𝕜 2 (Function.uncurry (fun _ : E => f)) (x,x) :=
    h.comp (x,x) hs
  have h₁ : ContDiffAt 𝕜 1 (fderiv 𝕜 f) x := by
    exact ContDiffAt.fderiv (f := fun _ : E => f) (g := fun y : E => y)
      h₀ contDiffAt_id (by decide)
  exact h₁.differentiableAt (by decide)

private lemma composeCoordinates {G H K : Type*} [Group G] [Group H] [Group K]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
    [ChartedSpace E G] [ChartedSpace F H] [ChartedSpace V K]
    {f : G → H} {g : H → K} {D : E →L[𝕜] F} {B : F →L[𝕜] V}
    (hc : ContinuousAt f 1) (h1 : f 1 = 1)
    (hf : HasFDerivAt (coordMap E F f) D (unitCoord E G))
    (hg : HasFDerivAt (coordMap F V g) B (unitCoord F H)) :
    HasFDerivAt (coordMap E V (fun x => g (f x))) (B.comp D) (unitCoord E G) := by
  have h := (atPoint (coordinatePoint E F f h1) hg).comp (unitCoord E G) hf
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [cancelCoordinate E F f hc h1] with z hz
  change chartAt V (1 : K) (g (f ((chartAt E (1 : G)).symm z))) =
    chartAt V (1 : K) (g ((chartAt F (1 : H)).symm (coordMap E F f z)))
  rw [hz]

end Calculus

private lemma constDerivative (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (x : E) (y : F) :
    HasFDerivAt (fun _ : E => y) (0 : E →L[𝕜] F) x := by
  apply hasFDerivAt_const

private lemma topologicalLie (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(𝕜,E) ∞ G] : IsTopologicalGroup G := by
  have a : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have i : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,E) ∞ (fun x : G => x) := contMDiff_id
  exact { continuous_mul := (a.mul b).continuous, continuous_inv := i.inv.continuous }

section SmoothCharts

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
  (E F : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma smoothCoordinates {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [ChartedSpace E G] [ChartedSpace F H]
    (f : G → H) (hf : ContMDiff 𝓘(𝕜,E) 𝓘(𝕜,F) ∞ f) (h1 : f 1 = 1) :
    ContDiffAt 𝕜 2 (coordMap E F f) (unitCoord E G) := by
  have h := hf 1
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨z,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun z : E => chartAt F (f 1)
    (f ((chartAt E (1 : G)).symm z))) (unitCoord E G) at d
  rw [h1] at d
  exact d.of_le (by decide)

variable (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(𝕜,E) ∞ G]

private lemma productSmooth :
    ContDiffAt 𝕜 2 (productChart E G) (unitCoord E G,unitCoord E G) := by
  have a : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h := (a.mul b) ((1 : G), (1 : G))
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun z : E × E => chartAt E ((1 : G) * 1)
    ((chartAt E (1 : G)).symm z.1 * (chartAt E (1 : G)).symm z.2))
    (unitCoord E G,unitCoord E G) at d
  rw [one_mul] at d
  exact d.of_le (by decide)

private lemma shiftSmooth :
    ContDiffAt 𝕜 2 (shiftChart E G) (unitCoord E G,unitCoord E G) := by
  have a : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.1) := contMDiff_fst
  have b : ContMDiff ((𝓘(𝕜,E)).prod (𝓘(𝕜,E))) 𝓘(𝕜,E) ∞
      (fun p : G × G => p.2) := contMDiff_snd
  have h := (a.inv.mul b) ((1 : G),(1 : G))
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨z.1,z.2⟩,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun z : E × E => chartAt E (((1 : G)⁻¹) * 1)
    (((chartAt E (1 : G)).symm z.1)⁻¹ * (chartAt E (1 : G)).symm z.2))
    (unitCoord E G,unitCoord E G) at d
  rw [inv_one,one_mul] at d
  exact d.of_le (by decide)

private lemma actionSmooth :
    ContDiffAt 𝕜 2 (actionChart E G)
      ((unitCoord E G,unitCoord E G),unitCoord E G) := by
  let I := 𝓘(𝕜,E)
  have p : ContMDiff ((I.prod I).prod I) (I.prod I) ∞
      (fun z : (G × G) × G => z.1) := contMDiff_fst
  have q : ContMDiff ((I.prod I).prod I) I ∞
      (fun z : (G × G) × G => z.2) := contMDiff_snd
  have l : ContMDiff (I.prod I) I ∞ (fun z : G × G => z.1) := contMDiff_fst
  have r : ContMDiff (I.prod I) I ∞ (fun z : G × G => z.2) := contMDiff_snd
  have h := (((l.comp p).mul q).mul (r.comp p).inv)
    (((1 : G),(1 : G)),(1 : G))
  rw [contMDiffAt_iff] at h
  have d := h.2.contDiffAt (by
    refine Filter.mem_of_superset Filter.univ_mem ?_
    intro z _
    exact ⟨⟨⟨z.1.1,z.1.2⟩,z.2⟩,rfl⟩)
  change ContDiffAt 𝕜 ∞ (fun z : (E × E) × E =>
    chartAt E ((1 : G) * 1 * (1 : G)⁻¹)
      ((chartAt E (1 : G)).symm z.1.1 * (chartAt E (1 : G)).symm z.2 *
        ((chartAt E (1 : G)).symm z.1.2)⁻¹))
    ((unitCoord E G,unitCoord E G),unitCoord E G) at d
  rw [inv_one,one_mul,one_mul] at d
  exact d.of_le (by decide)

private lemma verticalDiff :
    DifferentiableAt 𝕜 (fun x => fderiv 𝕜 (productChart E G) (x,unitCoord E G))
      (unitCoord E G) := by
  let a := unitCoord E G
  have h : DifferentiableAt 𝕜 (fun x : E => (x,a)) a :=
    differentiableAt_id.prodMk (constDerivative 𝕜 a a).differentiableAt
  change DifferentiableAt 𝕜 (fderiv 𝕜 (productChart E G) ∘ (fun x : E => (x,a))) a
  refine DifferentiableAt.comp a ?_ h
  exact derivativeDiff (productSmooth 𝕜 E G)

end SmoothCharts

section BracketComparison

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace X G]

private def realField (v x : X) : X :=
  fderiv ℝ (productChart X G) (x,unitCoord X G) (0,v)

private def realBracket (u v : X) : X :=
  fderiv ℝ (realField X G v) (unitCoord X G) u -
  fderiv ℝ (realField X G u) (unitCoord X G) v

variable [LieGroup 𝓘(ℝ,X) ∞ G]

private lemma realFieldDiff (v : X) :
    DifferentiableAt ℝ (realField X G v) (unitCoord X G) :=
  (ContinuousLinearMap.apply ℝ X ((0 : X),v)).differentiableAt.comp
    (unitCoord X G) (verticalDiff ℝ X G)

private lemma realFieldOne (v : X) : realField X G v (unitCoord X G) = v := by
  let a := unitCoord X G
  have hi : HasFDerivAt (fun y : X => y) (ContinuousLinearMap.id ℝ X) a :=
    hasFDerivAt_id a
  have hd := ((productSmooth ℝ X G).differentiableAt (by decide)).hasFDerivAt.comp
    a ((constDerivative ℝ a a).prodMk hi)
  have h : (productChart X G ∘ (fun y : X => (a,y))) =ᶠ[𝓝 a] (fun y => y) :=
    productLeft X G
  exact DFunLike.congr_fun (hd.unique (hi.congr_of_eventuallyEq h)) v

end BracketComparison

section ComplexFrame

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (P : Type*) [Group P] [TopologicalSpace P] [ChartedSpace E P]
  [LieGroup 𝓘(ℂ,E) ∞ P]

private lemma complexFrameDiff :
    DifferentiableAt ℂ (frame (chartAt E (1 : P))) (unitCoord E P) := by
  let i : E →L[ℂ] E × E := (0 : E →L[ℂ] E).prod (ContinuousLinearMap.id ℂ E)
  have hi : DifferentiableAt ℂ (fun _ : E => i) (unitCoord E P) := by
    apply differentiableAt_const
  exact (verticalDiff ℂ E P).clm_comp hi

end ComplexFrame

section NaturalBracket

variable (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G P : Type*} [Group G] [Group P] [TopologicalSpace G] [TopologicalSpace P]
  [ChartedSpace X G] [ChartedSpace E P]
  [LieGroup 𝓘(ℝ,X) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ P]

private lemma fieldIdentity (f : G →* P)
    (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ f) (v : X) :
    ∀ᶠ x in 𝓝 (unitCoord X G),
      fderiv ℝ (coordMap X E f) x (realField X G v x) =
        frame (chartAt E (1 : P)) (coordMap X E f x) (differential X E f v) := by
  letI : IsTopologicalGroup G := topologicalLie ℝ X G
  let a := unitCoord X G
  let b := unitCoord E P
  let c := coordMap X E f
  let m := productChart X G
  let n := productChart E P
  have hc : ContDiffAt ℝ 2 c a := smoothCoordinates ℝ X E f hf (map_one f)
  have ca : c a = b := coordinatePoint X E f (map_one f)
  have dc : HasFDerivAt c (differential X E f) a :=
    (hc.differentiableAt (by decide)).hasFDerivAt
  have tc : Tendsto c (𝓝 a) (𝓝 b) := limitAt hc.continuousAt ca
  have tm : Tendsto (fun x : X => (x,a)) (𝓝 a) (𝓝 (a,a)) :=
    pairLimit tendsto_id tendsto_const_nhds
  have tn : Tendsto (fun x => (c x,b)) (𝓝 a) (𝓝 (b,b)) :=
    pairLimit tc tendsto_const_nhds
  filter_upwards [nearDiff hc,tm.eventually (nearDiff (productSmooth ℝ X G)),
    tn.eventually (nearDiff (productSmooth ℂ E P)),productRight X G,
    homProductGerm X E f hf.continuous] with x hcx hmx hnx hr he
  have hi : HasFDerivAt (fun y : X => y) (ContinuousLinearMap.id ℝ X) a :=
    hasFDerivAt_id a
  have dm := hmx.hasFDerivAt.comp a ((constDerivative ℝ a x).prodMk hi)
  have hc' : DifferentiableAt ℝ c (m (x,a)) := by
    change m (x,a) = x at hr
    rw [hr]
    exact hcx
  have dl := hc'.hasFDerivAt.comp a dm
  have ep : (c x,c a) = (c x,b) := by rw [ca]
  have dn := atPoint ep (hnx.hasFDerivAt.restrictScalars ℝ)
  have dr := dn.comp a ((constDerivative ℝ a (c x)).prodMk dc)
  have eg : (c ∘ (m ∘ (fun y : X => (x,y)))) =ᶠ[𝓝 a]
      (n ∘ (fun y => (c x,c y))) := he
  have eq := dl.unique (dr.congr_of_eventuallyEq eg)
  change m (x,a) = x at hr
  rw [hr] at eq
  exact DFunLike.congr_fun eq v

private lemma bracketNaturality [FiniteDimensional ℂ E] (f : G →* P)
    (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ f) (u v : X) :
    differential X E f (realBracket X G u v) =
      leftBracket (chartAt E (1 : P)) (differential X E f u) (differential X E f v) := by
  letI := FiniteDimensional.completeSpace ℂ E
  let a := unitCoord X G
  let b := unitCoord E P
  let c := coordMap X E f
  let D := differential X E f
  let k := frame (chartAt E (1 : P))
  have hc : ContDiffAt ℝ 2 c a := smoothCoordinates ℝ X E f hf (map_one f)
  have ca : c a = b := coordinatePoint X E f (map_one f)
  have dc : HasFDerivAt c D a := (hc.differentiableAt (by decide)).hasFDerivAt
  have mixed (x y : X) :
      D (fderiv ℝ (realField X G y) a x) + fderiv ℝ (fderiv ℝ c) a x y =
        fderiv ℂ k b (D x) (D y) := by
    have dl := (derivativeDiff hc).hasFDerivAt.clm_apply (realFieldDiff X G y).hasFDerivAt
    have dk := (ContinuousLinearMap.apply ℂ E (D y)).hasFDerivAt.comp b
      (complexFrameDiff E P).hasFDerivAt
    have dr := (atPoint ca (dk.restrictScalars ℝ)).comp a dc
    have ee := dl.unique (dr.congr_of_eventuallyEq (fieldIdentity X E f hf y))
    have eval := DFunLike.congr_fun ee x
    rw [realFieldOne X G y] at eval
    first | exact eval | exact (add_comm _ _).trans eval
  have symm : fderiv ℝ (fderiv ℝ c) a u v = fderiv ℝ (fderiv ℝ c) a v u :=
    hc.isSymmSndFDerivAt (by simp) u v
  change D (fderiv ℝ (realField X G v) a u - fderiv ℝ (realField X G u) a v) =
    fderiv ℂ k b (D u) (D v) - fderiv ℂ k b (D v) (D u)
  rw [map_sub,← mixed u v,← mixed v u,symm]
  abel

end NaturalBracket

section Span

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : Type*} [Group P] [TopologicalSpace P]

private lemma bracketSplitRight (e : OpenPartialHomeomorph P E) (x y z : E) :
    leftBracket e x (y + Complex.I • z) =
      leftBracket e x y + Complex.I • leftBracket e x z := by
  simp only [leftBracket,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_sub]
  abel

private lemma bracketSplitLeft (e : OpenPartialHomeomorph P E) (x y z : E) :
    leftBracket e (x + Complex.I • y) z =
      leftBracket e x z + Complex.I • leftBracket e y z := by
  simp only [leftBracket,map_add,map_smul,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_sub]
  abel

end Span

private lemma extensionBracket
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G P H : Type*} [Group G] [Group P] [Group H]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace H]
    [ChartedSpace X G] [ChartedSpace E P] [ChartedSpace F H]
    [LieGroup 𝓘(ℝ,X) ∞ G] [LieGroup 𝓘(ℂ,E) ∞ P] [LieGroup 𝓘(ℂ,F) ∞ H]
    (j : G →* P) (f : G →* H)
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ j)
    (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ f)
    (hs : Function.Surjective (fun z : X × X =>
      differential X E j z.1 + Complex.I • differential X E j z.2))
    (A : E →ₗ[ℂ] F) (ha : ∀ x, A (differential X E j x) = differential X F f x) :
    ∀ x y, A (leftBracket (chartAt E (1 : P)) x y) =
      leftBracket (chartAt F (1 : H)) (A x) (A y) := by
  let J := differential X E j
  let e := chartAt E (1 : P)
  let k := chartAt F (1 : H)
  have h₀ (x y : X) : A (leftBracket e (J x) (J y)) =
      leftBracket k (A (J x)) (A (J y)) := by
    change A (leftBracket (chartAt E (1 : P)) (differential X E j x)
        (differential X E j y)) = leftBracket (chartAt F (1 : H))
        (A (differential X E j x)) (A (differential X E j y))
    rw [← bracketNaturality X E j hj x y,ha,bracketNaturality X F f hf,ha,ha]
  have h₁ (x : X) (y : E) : A (leftBracket e (J x) y) =
      leftBracket k (A (J x)) (A y) := by
    obtain ⟨⟨u,v⟩,hy⟩ := hs y
    change J u + Complex.I • J v = y at hy
    subst y
    simp only [bracketSplitRight,map_add,map_smul,h₀]
  intro x y
  obtain ⟨⟨u,v⟩,hx⟩ := hs x
  change J u + Complex.I • J v = x at hx
  subst x
  change A (leftBracket e (J u + Complex.I • J v) y) =
    leftBracket k (A (J u + Complex.I • J v)) (A y)
  simp only [bracketSplitLeft,map_add,map_smul,h₁]

/-! Path products and continuation. -/

section Products

variable {G H : Type*} [Group G] [Group H]

private def LocalLaw (U : Set G) (b : G → H) : Prop :=
  ∀ x y, x ∈ U → y ∈ U → x * y ∈ U → b (x * y) = b x * b y

private def step (b : G → H) (x y : G) : H := b (x⁻¹ * y)

private lemma joinStep {U : Set G} {b : G → H} (hm : LocalLaw U b)
    {x y z : G} (hxy : x⁻¹ * y ∈ U) (hyz : y⁻¹ * z ∈ U)
    (hxz : x⁻¹ * z ∈ U) :
    step b x y * step b y z = step b x z := by
  have h : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by
    rw [mul_assoc,mul_inv_cancel_left]
  have hp : (x⁻¹ * y) * (y⁻¹ * z) ∈ U := by rw [h]; exact hxz
  unfold step
  rw [← hm _ _ hxy hyz hp,h]

private lemma pullLaw {K : Type*} [Group K] (q : K →* G)
    {U : Set G} {b : G → H} (hm : LocalLaw U b) :
    LocalLaw ((q : K → G) ⁻¹' U) (fun x => b (q x)) := by
  intro x y hx hy hxy
  change q (x * y) ∈ U at hxy
  change b (q (x * y)) = b (q x) * b (q y)
  rw [map_mul] at hxy ⊢
  exact hm _ _ hx hy hxy

private def Follows (b : G → H) (c : unitInterval → G) (a : unitInterval → H) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 t, a u = a t * step b (c t) (c u)

private def Ends (b : G → H) (c : unitInterval → G) (z : H) : Prop :=
  ∃ a : unitInterval → H, a 0 = 1 ∧ Follows b c a ∧ a 1 = z

private lemma endpointUnique {b : G → H} {c : unitInterval → G} {z w : H}
    (hz : Ends b c z) (hw : Ends b c w) : z = w := by
  obtain ⟨a,ha,ha',rfl⟩ := hz
  obtain ⟨d,hd,hd',rfl⟩ := hw
  refine propagate (fun t => a t = d t) 0 (ha.trans hd.symm) ?_ 1
  intro t
  filter_upwards [ha' t,hd' t] with u hu hu'
  rw [hu,hu']
  exact ⟨fun e => mul_right_cancel e,fun e => congrArg (fun v => v * step b (c t) (c u)) e⟩

end Products

private lemma segmentNeighborhood {V : Set unitInterval} {x : unitInterval}
    (h : V ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∀ t : unitInterval,
      (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x) → t ∈ V := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  intro t ht
  apply hsub
  change dist (t : ℝ) (x : ℝ) < r
  change dist (y : ℝ) (x : ℝ) < r at hy
  change ((x : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (y : ℝ)) ∨
    ((y : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (x : ℝ)) at ht
  rw [Real.dist_eq,abs_lt] at hy ⊢
  rcases hy with ⟨hl,hu⟩
  rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> constructor <;> linarith

section Continuation

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : Set G} {b : G → H}

private lemma localLawGerm (ho : IsOpen U) (hu : (1 : G) ∈ U)
    (hm : LocalLaw U b) :
    ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G), b (x * y) = b x * b y := by
  filter_upwards [ho.mem_nhds hu] with x hx
  have t : Tendsto (fun y : G => x * y) (𝓝 (1 : G)) (𝓝 x) :=
    limitAt (continuousAt_const.mul continuousAt_id) (mul_one x)
  filter_upwards [ho.mem_nhds hu,t (ho.mem_nhds hx)] with y hy hxy
  exact hm x y hx hy hxy

private lemma pathPrimitive (ho : IsOpen U) (hu : (1 : G) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) (c : unitInterval → G) (hc : Continuous c) :
    ∃ a : unitInterval → H, a 0 = 1 ∧ Follows b c a := by
  classical
  let P : unitInterval → Prop := fun t => ∃ a : unitInterval → H, a 0 = 1 ∧
    ∀ i, i ≤ t → ∀ᶠ u in 𝓝 i, u ≤ t → a u = a i * step b (c i) (c u)
  have start : P 0 := by
    refine ⟨fun _ => 1,rfl,?_⟩
    intro i hi
    refine Eventually.of_forall ?_
    intro u hu'
    have ei : i = 0 := le_antisymm hi i.property.1
    have eu : u = 0 := le_antisymm hu' u.property.1
    subst i
    subst u
    simp [step,hb]
  have down {s t : unitInterval} (hst : s ≤ t) : P t → P s := by
    rintro ⟨a,ha,hs⟩
    refine ⟨a,ha,?_⟩
    intro i hi
    exact (hs i (hi.trans hst)).mono fun _ h h' => h (h'.trans hst)
  have up {s t : unitInterval} (hst : s ≤ t)
      (small : ∀ i, s ≤ i → i ≤ t → ∀ j, s ≤ j → j ≤ t → (c i)⁻¹ * c j ∈ U) :
      P s → P t := by
    rintro ⟨a,ha,hs⟩
    let v (u : unitInterval) := if u ≤ s then a u else a s * step b (c s) (c u)
    refine ⟨v,?_,?_⟩
    · have h0 : (0 : unitInterval) ≤ s := s.property.1
      simp only [v,if_pos h0,ha]
    intro i hi
    rcases lt_trichotomy i s with hil | hie | hig
    · filter_upwards [hs i hil.le,Iio_mem_nhds hil] with u he hu'
      intro _
      have hle : u ≤ s := (show u < s from hu').le
      simp only [v,if_pos hle,if_pos hil.le,he hle]
    · subst i
      filter_upwards [hs s le_rfl] with u he
      intro _
      by_cases hle : u ≤ s
      · simp only [v,if_pos hle,if_pos (le_refl s),he hle]
      · simp only [v,if_neg hle,if_pos (le_refl s)]
    · filter_upwards [Ioi_mem_nhds hig] with u hu'
      intro hut
      have hsu : s < u := hu'
      have eq := joinStep hm (small s le_rfl hst i hig.le hi)
        (small i hig.le hi u hsu.le hut) (small s le_rfl hst u hsu.le hut)
      simp only [v,if_neg (not_le_of_gt hsu),if_neg (not_le_of_gt hig),mul_assoc,eq]
  have all : ∀ t, P t := by
    refine propagate P 0 start ?_
    intro t
    have hlim : Tendsto (fun z : unitInterval × unitInterval =>
        (c z.1)⁻¹ * c z.2) (𝓝 (t,t)) (𝓝 (1 : G)) :=
      limitAt (((hc.comp continuous_fst).inv.mul (hc.comp continuous_snd)).continuousAt)
        (inv_mul_cancel _)
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hlim (ho.mem_nhds hu))
    filter_upwards [segmentNeighborhood (inter_mem hV hW)] with r hr
    rcases le_total t r with htr | hrt
    · refine ⟨down htr,up htr ?_⟩
      intro i hti hir j htj hjr
      exact hVW (show (i,j) ∈ V ×ˢ W from
        ⟨(hr i (Or.inl ⟨hti,hir⟩)).1,(hr j (Or.inl ⟨htj,hjr⟩)).2⟩)
    · refine ⟨up hrt ?_,down hrt⟩
      intro i hri hit j hrj hjt
      exact hVW (show (i,j) ∈ V ×ˢ W from
        ⟨(hr i (Or.inr ⟨hri,hit⟩)).1,(hr j (Or.inr ⟨hrj,hjt⟩)).2⟩)
  obtain ⟨a,ha,ha'⟩ := all 1
  refine ⟨a,ha,?_⟩
  intro t
  exact (ha' t t.property.2).mono fun u h => h u.property.2

/-- Comparing the two routes to the diagonal of a small quadrilateral. -/
private lemma transportPrimitive (ho : IsOpen U) (hu : (1 : G) ∈ U)
    (hm : LocalLaw U b) {c d : unitInterval → G} (hc : Continuous c)
    (hd : Continuous d) (hclose : ∀ t, (c t)⁻¹ * d t ∈ U)
    {a : unitInterval → H} (ha : Follows b c a) :
    Follows b d (fun t => a t * step b (c t) (d t)) := by
  intro t
  have dc : Tendsto (fun u => (c t)⁻¹ * c u) (𝓝 t) (𝓝 (1 : G)) :=
    incrementLimit hc.continuousAt
  have dd : Tendsto (fun u => (d t)⁻¹ * d u) (𝓝 t) (𝓝 (1 : G)) :=
    incrementLimit hd.continuousAt
  have cd : Tendsto (fun u => (c t)⁻¹ * d u) (𝓝 t) (𝓝 ((c t)⁻¹ * d t)) :=
    continuousAt_const.mul hd.continuousAt
  filter_upwards [ha t,dc (ho.mem_nhds hu),dd (ho.mem_nhds hu),
    cd (ho.mem_nhds (hclose t))] with u hau hcu hdu hdiag
  rw [hau,mul_assoc,mul_assoc,joinStep hm hcu (hclose u) hdiag,
    joinStep hm (hclose t) hdu hdiag]

private lemma transportEndpoint (ho : IsOpen U) (hu : (1 : G) ∈ U)
    (hb : b 1 = 1) (hm : LocalLaw U b) {c d : unitInterval → G}
    (hc : Continuous c) (hd : Continuous d) (hclose : ∀ t, (c t)⁻¹ * d t ∈ U)
    (e0 : c 0 = d 0) (e1 : c 1 = d 1) {z : H} (hz : Ends b c z) : Ends b d z := by
  obtain ⟨a,ha,ha',he⟩ := hz
  refine ⟨fun t => a t * step b (c t) (d t),?_,
    transportPrimitive ho hu hm hc hd hclose ha',?_⟩
  · simp [step,e0,ha,hb]
  · simp [step,e1,he,hb]

end Continuation

private lemma compactTube (s : unitInterval) (P : unitInterval → unitInterval → Prop)
    (h : ∀ t, ∀ᶠ z in 𝓝 (s,t), P z.1 z.2) :
    ∀ᶠ r in 𝓝 s, ∀ t, P r t := by
  classical
  have boxes (t : unitInterval) : ∃ V W : Set unitInterval,
      V ∈ 𝓝 s ∧ IsOpen W ∧ t ∈ W ∧ ∀ r ∈ V, ∀ u ∈ W, P r u := by
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (h t)
    obtain ⟨W',hsub,hopen,ht⟩ := mem_nhds_iff.mp hW
    exact ⟨V,W',hV,hopen,ht,fun r hr u hu =>
      hVW (show (r,u) ∈ V ×ˢ W from ⟨hr,hsub hu⟩)⟩
  choose V W hv hw hmem hp using boxes
  have cov : (univ : Set unitInterval) ⊆ ⋃ i, W i :=
    fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩
  obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover W hw cov
  have finite (g : Finset unitInterval) : ∀ᶠ r in 𝓝 s, ∀ i ∈ g, r ∈ V i := by
    induction g using Finset.induction_on with
    | empty => simp
    | @insert i g _ ih =>
      filter_upwards [hv i,ih] with r hr hrg
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjg
      · subst j
        exact hr
      · exact hrg j hjg
  filter_upwards [finite f] with r hr
  intro t
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hf (mem_univ t))
  obtain ⟨hif,hit⟩ := mem_iUnion.mp hi
  exact hp i r (hr i hif) t hit

section Homotopy

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : Set G} {b : G → H}

private lemma homotopyEndpoint (hs : SimplyConnectedAtOne G)
    (ho : IsOpen U) (hu : (1 : G) ∈ U) (hb : b 1 = 1) (hm : LocalLaw U b)
    {c d : unitInterval → G} (hc : Continuous c) (hd : Continuous d)
    (hc0 : c 0 = 1) (hd0 : d 0 = 1) (e : c 1 = d 1)
    {z : H} (hz : Ends b c z) : Ends b d z := by
  obtain ⟨w,hw,wl,wr,w0,w1⟩ := hs.2 c d hc hd hc0 hd0 e
  let row (r t : unitInterval) := w (r,t)
  have rowCont (r : unitInterval) : Continuous (row r) :=
    hw.comp (continuous_const.prodMk continuous_id)
  have close (s : unitInterval) : ∀ᶠ r in 𝓝 s, ∀ t,
      (row s t)⁻¹ * row r t ∈ U ∧ (row r t)⁻¹ * row s t ∈ U := by
    apply compactTube
    intro t
    have l : Continuous (fun p : unitInterval × unitInterval => w (s,p.2)) :=
      hw.comp (continuous_const.prodMk continuous_snd)
    have t₁ : Tendsto (fun p : unitInterval × unitInterval => (w (s,p.2))⁻¹ * w p)
        (𝓝 (s,t)) (𝓝 (1 : G)) :=
      limitAt (l.inv.mul hw).continuousAt (inv_mul_cancel _)
    have t₂ : Tendsto (fun p : unitInterval × unitInterval => (w p)⁻¹ * w (s,p.2))
        (𝓝 (s,t)) (𝓝 (1 : G)) :=
      limitAt (hw.inv.mul l).continuousAt (inv_mul_cancel _)
    filter_upwards [t₁ (ho.mem_nhds hu),t₂ (ho.mem_nhds hu)] with p hp hp'
    exact ⟨hp,hp'⟩
  have hstart : Ends b (row 0) z := by
    rw [show row 0 = c from funext wl]
    exact hz
  have all : ∀ r, Ends b (row r) z := by
    refine propagate (fun r => Ends b (row r) z) 0 hstart ?_
    intro s
    filter_upwards [close s] with r hr
    constructor
    · exact transportEndpoint ho hu hb hm (rowCont r) (rowCont s)
        (fun t => (hr t).2) ((w0 r).trans (w0 s).symm) ((w1 r).trans (w1 s).symm)
    · exact transportEndpoint ho hu hb hm (rowCont s) (rowCont r)
        (fun t => (hr t).1) ((w0 s).trans (w0 r).symm) ((w1 s).trans (w1 r).symm)
  have h := all 1
  rw [show row 1 = d from funext wr] at h
  exact h

private lemma shortPaths (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V G] (ho : IsOpen U) (hu : (1 : G) ∈ U) :
    ∀ᶠ y in 𝓝 (1 : G), ∃ c : unitInterval → G,
      Continuous c ∧ c 0 = 1 ∧ c 1 = y ∧ ∀ t, c t ∈ U := by
  let e := chartAt V (1 : G)
  have h1 : (1 : G) ∈ e.source := mem_chart_source V (1 : G)
  have nh : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e 1) :=
    inter_mem (e.open_target.mem_nhds (e.map_source h1))
      ((decodeLimit V G) (ho.mem_nhds hu))
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp nh
  have te : Tendsto e (𝓝 (1 : G)) (𝓝 (e 1)) := e.continuousAt h1
  filter_upwards [e.open_source.mem_nhds h1,te (Metric.ball_mem_nhds (e 1) hr)]
    with y hy hy'
  let l (t : unitInterval) := (t : ℝ) • (e y - e 1) + e 1
  have ct : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  have cc : Continuous (fun _ : unitInterval => e y - e 1) := continuous_const
  have cl : Continuous l := (ct.smul cc).add continuous_const
  have hl (t : unitInterval) : l t ∈ e.target ∩ e.symm ⁻¹' U := by
    apply hrsub
    change dist (l t) (e 1) < r
    rw [dist_eq_norm,show l t - e 1 = (t : ℝ) • (e y - e 1) by
      simp only [l,add_sub_cancel_right],norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2)
    rw [← dist_eq_norm]
    exact hy'
  have l0 : l 0 = e 1 := by
    change (0 : ℝ) • (e y - e 1) + e 1 = e 1
    rw [zero_smul,zero_add]
  have l1 : l 1 = e y := by
    change (1 : ℝ) • (e y - e 1) + e 1 = e y
    rw [one_smul,sub_add_cancel]
  refine ⟨fun t => e.symm (l t),?_,?_,?_,fun t => (hl t).2⟩
  · exact continuous_iff_continuousAt.mpr fun t =>
      (e.symm.continuousAt (hl t).1).comp cl.continuousAt
  · exact (congrArg e.symm l0).trans (e.left_inv h1)
  · exact (congrArg e.symm l1).trans (e.left_inv hy)

private lemma continueHom (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ChartedSpace V G] (hs : SimplyConnectedAtOne G)
    (ho : IsOpen U) (hu : (1 : G) ∈ U) (hb : b 1 = 1) (hm : LocalLaw U b) :
    ∃ Φ : G →* H, (Φ : G → H) =ᶠ[𝓝 (1 : G)] b := by
  classical
  have ex (x : G) : ∃ z : H, ∀ c : unitInterval → G,
      Continuous c → c 0 = 1 → c 1 = x → Ends b c z := by
    obtain ⟨c,hc,h0,h1⟩ := hs.1 x
    obtain ⟨a,ha,ha'⟩ := pathPrimitive ho hu hb hm c hc
    refine ⟨a 1,?_⟩
    intro d hd hd0 hd1
    exact homotopyEndpoint hs ho hu hb hm hc hd h0 hd0 (h1.trans hd1.symm)
      ⟨a,ha,ha',rfl⟩
  choose F hF using ex
  have F1 : F 1 = 1 := by
    refine endpointUnique (hF 1 (fun _ => 1) continuous_const rfl rfl) ?_
    refine ⟨fun _ => 1,rfl,?_,rfl⟩
    intro t
    exact Eventually.of_forall fun _ => by simp [step,hb]
  have inc (x : G) : ∀ᶠ y in 𝓝 x, F y = F x * step b x y := by
    obtain ⟨c,hc,hc0,hc1⟩ := hs.1 x
    obtain ⟨a,ha,ha',ha1⟩ := hF x c hc hc0 hc1
    have tx : Tendsto (fun y : G => x⁻¹ * y) (𝓝 x) (𝓝 (1 : G)) :=
      limitAt (continuousAt_const.mul continuousAt_id) (inv_mul_cancel _)
    filter_upwards [tx.eventually (shortPaths V ho hu)] with y hy
    obtain ⟨d,hd,hd0,hd1,hdu⟩ := hy
    let p (t : unitInterval) := c t * d t
    have hp : Continuous p := hc.mul hd
    have hp0 : p 0 = 1 := by simp [p,hc0,hd0]
    have hp1 : p 1 = y := by simp [p,hc1,hd1]
    have close (t : unitInterval) : (c t)⁻¹ * p t ∈ U := by
      simpa only [p,inv_mul_cancel_left] using hdu t
    refine endpointUnique (hF y p hp hp0 hp1) ?_
    refine ⟨fun t => a t * step b (c t) (p t),?_,
      transportPrimitive ho hu hm hc hp close ha',?_⟩
    · simp [step,hc0,hp0,ha,hb]
    · simp only [ha1,hc1,hp1]
  have mulF (x y : G) : F (x * y) = F x * F y := by
    refine pathPropagate hs (fun z => F (x * z) = F x * F z)
      (by simp [F1]) ?_ y
    intro z
    have t : Tendsto (fun w : G => x * w) (𝓝 z) (𝓝 (x * z)) :=
      continuousAt_const.mul continuousAt_id
    filter_upwards [t.eventually (inc (x * z)),inc z] with w h₁ h₂
    have e : step b (x * z) (x * w) = step b z w := by
      simp [step,mul_inv_rev,mul_assoc]
    rw [h₁,h₂,e,← mul_assoc]
    exact ⟨fun h => mul_right_cancel h,fun h => congrArg (fun k => k * step b z w) h⟩
  let Φ : G →* H := { toFun := F, map_one' := F1, map_mul' := mulF }
  refine ⟨Φ,?_⟩
  filter_upwards [inc (1 : G)] with y hy
  change F y = b y
  simpa only [step,F1,inv_one,one_mul] using hy

end Homotopy

/-! Local uniqueness of integration in real identity coordinates. -/

private lemma locallyConstant {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {a : X}
    (h : ∀ᶠ x in 𝓝 a, HasFDerivAt f (0 : X →L[ℝ] F) x) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (show {x | HasFDerivAt f (0 : X →L[ℝ] F) x} ∈ 𝓝 a from h)
  have hd (x : X) (hx : x ∈ Metric.ball a r) : HasFDerivAt f (0 : X →L[ℝ] F) x :=
    hsub hx
  filter_upwards [Metric.ball_mem_nhds a hr] with x hx
  have bound := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le
    (f := f) (C := 0) (fun y hy => (hd y hy).differentiableAt)
    (fun y hy => by simp [(hd y hy).fderiv]) (Metric.mem_ball_self hr) hx
  rw [zero_mul] at bound
  have e := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))
  first | exact e | exact e.symm

section Uniqueness

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [ChartedSpace X G] [ChartedSpace F H] [LieGroup 𝓘(ℂ,F) ∞ H]

private lemma actionNear (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (H : Type*) [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup 𝓘(ℂ,F) ∞ H] :
    ∀ᶠ z in 𝓝 ((unitCoord F H,unitCoord F H),unitCoord F H),
      DifferentiableAt ℝ (actionChart F H) z := by
  filter_upwards [nearDiff (actionSmooth ℂ F H)] with z hz
  exact (hz.hasFDerivAt.restrictScalars ℝ).differentiableAt

private lemma quotientDerivative (u v : G → H) (cu : ContinuousAt u 1)
    (cv : ContinuousAt v 1) (u1 : u 1 = 1) (v1 : v 1 = 1)
    (D : X →L[ℝ] F)
    (du : HasFDerivAt (coordMap X F u) D (unitCoord X G))
    (dv : HasFDerivAt (coordMap X F v) D (unitCoord X G)) :
    HasFDerivAt (coordMap X F (fun x => u x * (v x)⁻¹))
      ((fderiv ℝ (actionChart F H) ((unitCoord F H,unitCoord F H),unitCoord F H)).comp
        ((D.prod D).prod (0 : X →L[ℝ] F))) (unitCoord X G) := by
  let a := unitCoord X G
  let b := unitCoord F H
  let e := chartAt X (1 : G)
  let k := chartAt F (1 : H)
  have eq : ((coordMap X F u a,coordMap X F v a),b) = ((b,b),b) := by
    rw [coordinatePoint X F u u1,coordinatePoint X F v v1]
  have h := (atPoint eq (actionNear F H).self_of_nhds.hasFDerivAt).comp a
    ((du.prodMk dv).prodMk (constDerivative ℝ a b))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [cancelCoordinate X F u cu u1,cancelCoordinate X F v cv v1]
    with z hu hv
  change k (u (e.symm z) * (v (e.symm z))⁻¹) =
    k (k.symm (coordMap X F u z) * k.symm (unitCoord F H) *
      (k.symm (coordMap X F v z))⁻¹)
  rw [hu,hv,decodePoint F H,mul_one]

private lemma translatedZero [IsTopologicalGroup G]
    (hs : ∀ᶠ x in 𝓝 (unitCoord X G), DifferentiableAt ℝ (shiftChart X G) (x,x))
    (u v w : G → H) (cu : ContinuousAt u 1) (cv : ContinuousAt v 1)
    (cw : ContinuousAt w 1) (u1 : u 1 = 1) (v1 : v 1 = 1) (w1 : w 1 = 1)
    (d : HasFDerivAt (coordMap X F w) (0 : X →L[ℝ] F) (unitCoord X G))
    (ht : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G),
      w (x * y) = u x * w y * (v x)⁻¹) :
    ∀ᶠ x in 𝓝 (unitCoord X G), HasFDerivAt (coordMap X F w) (0 : X →L[ℝ] F) x := by
  let a := unitCoord X G
  let b := unitCoord F H
  let e := chartAt X (1 : G)
  let k := chartAt F (1 : H)
  let χ := coordMap X F w
  have tl : Tendsto (fun x => ((coordMap X F u x,coordMap X F v x),b))
      (𝓝 a) (𝓝 ((b,b),b)) :=
    pairLimit (pairLimit (coordinateLimit X F u cu u1) (coordinateLimit X F v cv v1))
      tendsto_const_nhds
  filter_upwards [hs,cancelCoordinate X F u cu u1,cancelCoordinate X F v cv v1,
    (decodeLimit X G).eventually ht,
    e.open_target.mem_nhds (e.map_source (mem_chart_source X (1 : G))),
    tl.eventually (actionNear F H)] with x hx hu hv hm he hact
  let T (z : X) := shiftChart X G (x,z)
  have dt : DifferentiableAt ℝ T x :=
    hx.comp x ((constDerivative ℝ x x).differentiableAt.prodMk differentiableAt_id)
  have tx : T x = a := by
    change e ((e.symm x)⁻¹ * e.symm x) = e 1
    rw [inv_mul_cancel]
  have dz : HasFDerivAt (fun z => χ (T z)) (0 : X →L[ℝ] F) x :=
    (atPoint tx d).comp x dt.hasFDerivAt
  let r := (coordMap X F u x,coordMap X F v x)
  have dp : HasFDerivAt (fun z => (r,χ (T z)))
      (0 : X →L[ℝ] ((F × F) × F)) x :=
    (constDerivative ℝ x r).prodMk dz
  have ep : (r,χ (T x)) = (r,b) := by
    rw [tx]
    exact congrArg (Prod.mk r) (coordinatePoint X F w w1)
  have df := (atPoint ep hact.hasFDerivAt).comp x dp
  have zero (A : ((F × F) × F) →L[ℝ] F) :
      A.comp (0 : X →L[ℝ] ((F × F) × F)) = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact A.map_zero
  rw [zero] at df
  refine df.congr_of_eventuallyEq ?_
  have t : Tendsto T (𝓝 x) (𝓝 a) := limitAt dt.continuousAt tx
  have ts : Tendsto (fun z => (e.symm x)⁻¹ * e.symm z) (𝓝 x) (𝓝 (1 : G)) :=
    incrementLimit (e.symm.continuousAt he)
  filter_upwards [t.eventually (cancelCoordinate X F w cw w1),
    ((decodeLimit X G).comp t).eventually hm,
    ts (e.open_source.mem_nhds (mem_chart_source X (1 : G)))] with z hz hw hz'
  have ez : e.symm x * e.symm (T z) = e.symm z := by
    change e.symm x * e.symm (e ((e.symm x)⁻¹ * e.symm z)) = e.symm z
    rw [e.left_inv hz',mul_inv_cancel_left]
  change w (e.symm x * e.symm (T z)) = u (e.symm x) * w (e.symm (T z)) *
    (v (e.symm x))⁻¹ at hw
  rw [ez] at hw
  change k (w (e.symm z)) = k (k.symm (coordMap X F u x) *
    k.symm (coordMap X F w (T z)) * (k.symm (coordMap X F v x))⁻¹)
  rw [hu,hv,hz,hw]

private lemma agreeGerm [IsTopologicalGroup G]
    (hs : ∀ᶠ x in 𝓝 (unitCoord X G), DifferentiableAt ℝ (shiftChart X G) (x,x))
    (u v : G → H) (cu : ContinuousAt u 1) (cv : ContinuousAt v 1)
    (u1 : u 1 = 1) (v1 : v 1 = 1) (D : X →L[ℝ] F)
    (du : HasFDerivAt (coordMap X F u) D (unitCoord X G))
    (dv : HasFDerivAt (coordMap X F v) D (unitCoord X G))
    (mu : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G), u (x * y) = u x * u y)
    (mv : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G), v (x * y) = v x * v y) :
    u =ᶠ[𝓝 (1 : G)] v := by
  letI : IsTopologicalGroup H := topologicalLie ℂ F H
  let a := unitCoord X G
  let b := unitCoord F H
  let e := chartAt X (1 : G)
  let k := chartAt F (1 : H)
  let w (x : G) := u x * (v x)⁻¹
  have cw : ContinuousAt w 1 := cu.mul cv.inv
  have w1 : w 1 = 1 := by simp [w,u1,v1]
  have dd := quotientDerivative u v cu cv u1 v1 D du dv
  have dd' := quotientDerivative u u cu cu u1 u1 D du du
  have dc : HasFDerivAt (coordMap X F (fun x => u x * (u x)⁻¹))
      (0 : X →L[ℝ] F) a := by
    refine (constDerivative ℝ a b).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => by
      change k (u (e.symm z) * (u (e.symm z))⁻¹) = k 1
      rw [mul_inv_cancel]
  rw [dd'.unique dc] at dd
  have law : ∀ᶠ x in 𝓝 (1 : G), ∀ᶠ y in 𝓝 (1 : G),
      w (x * y) = u x * w y * (v x)⁻¹ := by
    filter_upwards [mu,mv] with x hx hx'
    filter_upwards [hx,hx'] with y hy hy'
    simp only [w,hy,hy',mul_inv_rev,mul_assoc]
  have dz := translatedZero hs u v w cu cv cw u1 v1 w1 dd law
  have eq := locallyConstant dz
  have te : Tendsto e (𝓝 (1 : G)) (𝓝 a) := e.continuousAt (mem_chart_source X (1 : G))
  have tw : Tendsto w (𝓝 (1 : G)) (𝓝 (1 : H)) := limitAt cw w1
  filter_upwards [te.eventually eq,e.open_source.mem_nhds (mem_chart_source X (1 : G)),
    tw (k.open_source.mem_nhds (mem_chart_source F (1 : H)))] with x he hx hw
  have h : k (w x) = k 1 := by
    change k (w (e.symm (e x))) = coordMap X F w a at he
    rw [e.left_inv hx,coordinatePoint X F w w1] at he
    exact he
  have hw1 := congrArg k.symm h
  rw [k.left_inv hw,k.left_inv (mem_chart_source F (1 : H))] at hw1
  change u x * (v x)⁻¹ = 1 at hw1
  calc
    u x = (u x * (v x)⁻¹) * v x := by simp [mul_assoc]
    _ = v x := by rw [hw1,one_mul]

end Uniqueness

private lemma restrictionGerm
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G P H : Type*} [Group G] [Group P] [Group H]
    [TopologicalSpace G] [TopologicalSpace P] [TopologicalSpace H]
    [ChartedSpace X G] [ChartedSpace E P] [ChartedSpace F H]
    [LieGroup 𝓘(ℝ,X) ∞ G] [LieGroup 𝓘(ℂ,F) ∞ H]
    (j : G →* P) (f : G →* H)
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ j)
    (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ f)
    (A : E →L[ℂ] F) (ha : ∀ x, A (differential X E j x) = differential X F f x)
    {U : Set P} {b : P → H} (ho : IsOpen U) (hu : (1 : P) ∈ U)
    (cb : ContinuousAt b 1) (hb : b 1 = 1)
    (db : HasFDerivAt (coordMap E F b) A (unitCoord E P)) (hm : LocalLaw U b) :
    (fun x => b (j x)) =ᶠ[𝓝 (1 : G)] (f : G → H) := by
  letI : IsTopologicalGroup G := topologicalLie ℝ X G
  have dj : HasFDerivAt (coordMap X E j) (differential X E j) (unitCoord X G) :=
    ((smoothCoordinates ℝ X E j hj (map_one j)).differentiableAt (by decide)).hasFDerivAt
  have df : HasFDerivAt (coordMap X F f) (differential X F f) (unitCoord X G) :=
    ((smoothCoordinates ℝ X F f hf (map_one f)).differentiableAt (by decide)).hasFDerivAt
  have d := composeCoordinates hj.continuous.continuousAt (map_one j) dj
    (db.restrictScalars ℝ)
  have e : (A.restrictScalars ℝ).comp (differential X E j) = differential X F f := by
    apply ContinuousLinearMap.ext
    intro x
    exact ha x
  rw [e] at d
  have cb' : ContinuousAt b (j 1) := by rw [map_one]; exact cb
  have hshift := (diagonalLimit (unitCoord X G)).eventually (nearDiff (shiftSmooth ℝ X G))
  have hpre : (1 : G) ∈ (j : G → P) ⁻¹' U := by
    change j 1 ∈ U
    rw [map_one]
    exact hu
  refine agreeGerm hshift (fun x => b (j x)) f (cb'.comp hj.continuous.continuousAt)
    hf.continuous.continuousAt (by rw [map_one,hb]) (map_one f) (differential X F f)
    d df (localLawGerm (ho.preimage hj.continuous) hpre (pullLaw j hm)) ?_
  exact Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul f x y

section Holomorphic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S H : Type*} [Group S] [Group H] [TopologicalSpace S] [TopologicalSpace H]
  [ChartedSpace V S] [ChartedSpace F H]
  [IsManifold 𝓘(ℂ,V) ∞ S] [IsManifold 𝓘(ℂ,F) ∞ H]
  [LieGroup 𝓘(ℂ,V) ∞ S] [LieGroup 𝓘(ℂ,F) ∞ H]

private lemma holomorphicFromOne (Φ : S →* H)
    (h : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,F) Φ 1) :
    MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,F) Φ := by
  intro s
  have cs : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun _ : S => s⁻¹) := by
    apply contMDiff_const
  have is : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ∞ (fun x : S => x) := contMDiff_id
  have ch : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (fun _ : H => Φ s) := by
    apply contMDiff_const
  have ih : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ (fun x : H => x) := contMDiff_id
  have hs : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,F) Φ (s⁻¹ * s) := by
    rw [inv_mul_cancel]
    exact h
  have d : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,F) (fun x => Φ s * Φ (s⁻¹ * x)) s :=
    ((ch.mul ih).mdifferentiable (by decide) (Φ (s⁻¹ * s))).comp s
      (hs.comp s ((cs.mul is).mdifferentiable (by decide) s))
  have e : (fun x => Φ s * Φ (s⁻¹ * x)) = (Φ : S → H) := by
    funext x
    rw [← map_mul,mul_inv_cancel_left]
  rw [e] at d
  exact d

private lemma uniqueIntegral (hs : SimplyConnectedAtOne S) (Φ Ψ : S →* H)
    (hΦ : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,F) Φ)
    (hΨ : MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,F) Ψ) (D : V →L[ℂ] F)
    (dΦ : HasFDerivAt (coordMap V F Φ) D (unitCoord V S))
    (dΨ : HasFDerivAt (coordMap V F Ψ) D (unitCoord V S)) : Φ = Ψ := by
  letI : IsTopologicalGroup S := topologicalLie ℂ V S
  have shift : ∀ᶠ x in 𝓝 (unitCoord V S), DifferentiableAt ℝ (shiftChart V S) (x,x) := by
    filter_upwards [(diagonalLimit (unitCoord V S)).eventually
      (nearDiff (shiftSmooth ℂ V S))] with x hx
    exact (hx.hasFDerivAt.restrictScalars ℝ).differentiableAt
  have germ := agreeGerm shift Φ Ψ (hΦ 1).continuousAt (hΨ 1).continuousAt
    (map_one Φ) (map_one Ψ) (D.restrictScalars ℝ)
    (dΦ.restrictScalars ℝ) (dΨ.restrictScalars ℝ)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul Φ x y)
    (Eventually.of_forall fun x => Eventually.of_forall fun y => map_mul Ψ x y)
  apply DFunLike.ext
  refine equalFromIncrements hs Φ Ψ ((map_one Φ).trans (map_one Ψ).symm) ?_
  intro x
  have t : Tendsto (fun y : S => x⁻¹ * y) (𝓝 x) (𝓝 (1 : S)) :=
    limitAt (continuousAt_const.mul continuousAt_id) (inv_mul_cancel _)
  filter_upwards [t.eventually germ] with y hy
  simpa only [map_mul,map_inv] using hy

end Holomorphic

/-- In the identity charts this continuous complex linear map is A composed
with the differential of the covering homomorphism. -/
def pullDifferential (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {S P : Type*} [Group S] [Group P] [TopologicalSpace S] [TopologicalSpace P]
    [ChartedSpace V S] [ChartedSpace E P] (q : S →* P) (A : E →ₗ[ℂ] F) :
    V →L[ℂ] F :=
  (⟨A,A.continuous_of_finiteDimensional⟩ : E →L[ℂ] F).comp
    (fderiv ℂ (coordMap V E q) (unitCoord V S))

/-- Universal integration compatible with the lifted compact subgroup.
The map q is written with codomain P and image the identity component.
Its covering assertion uses the subtype of that component. The formula
for A specifies it on every real-form decomposition. Uniqueness of Φ
is among all holomorphic homomorphisms with the prescribed differential,
independently of the final compatibility conclusion. -/
theorem integrateOnCover
    {X Y E F V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {P H S T : Type*}
    [Group P] [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    [ChartedSpace E P] [IsManifold 𝓘(ℂ,E) ∞ P] [LieGroup 𝓘(ℂ,E) ∞ P]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℂ,F) ∞ H] [LieGroup 𝓘(ℂ,F) ∞ H]
    [Group S] [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace V S] [IsManifold 𝓘(ℂ,V) ∞ S] [LieGroup 𝓘(ℂ,V) ∞ S]
    [Group T] [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [ChartedSpace Y T] [IsManifold 𝓘(ℝ,Y) ∞ T] [LieGroup 𝓘(ℝ,Y) ∞ T]
    (L : Subgroup P) [CompactSpace L] [ConnectedSpace L]
    [ChartedSpace X L] [IsManifold 𝓘(ℝ,X) ∞ L] [LieGroup 𝓘(ℝ,X) ∞ L]
    (hL : (L : Set P) ⊆ connectedComponent (1 : P))
    (hj : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ L.subtype)
    (hsplit : Function.Bijective (fun z : X × X => differential X E L.subtype z.1 +
      Complex.I • differential X E L.subtype z.2))
    (q : S →* P) (hqImage : Set.range (q : S → P) = connectedComponent (1 : P))
    (_hqCover : IsCoveringMap (fun s : S =>
      (⟨q s,by
        rw [← hqImage]
        exact ⟨s,rfl⟩⟩ : ↥(connectedComponent (1 : P)))))
    (hs : SimplyConnectedAtOne S)
    (hq : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ q)
    (p : T →* L) (_hpCover : IsCoveringMap (p : T → L))
    (_hpOnto : Function.Surjective p) (ht : SimplyConnectedAtOne T)
    (hp : ContMDiff 𝓘(ℝ,Y) 𝓘(ℝ,X) ∞ p)
    (ι : T → S) (hι : Continuous ι) (hι1 : ι 1 = 1)
    (hlift : ∀ t, q (ι t) = L.subtype (p t))
    (f : L →* H) (hf : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,F) ∞ f) :
    ∃ A : E →ₗ[ℂ] F,
      (∀ x y : X, A (differential X E L.subtype x + Complex.I • differential X E L.subtype y) =
        differential X F f x + Complex.I • differential X F f y) ∧
      ∃ Φ : S →* H, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,F) Φ ∧
        HasFDerivAt (coordMap V F Φ) (pullDifferential V q A) (unitCoord V S) ∧
        (∀ Ψ : S →* H, MDifferentiable 𝓘(ℂ,V) 𝓘(ℂ,F) Ψ →
          HasFDerivAt (coordMap V F Ψ) (pullDifferential V q A) (unitCoord V S) → Ψ = Φ) ∧
        (Φ : S → H) ∘ ι = (f : L → H) ∘ (p : T → L) := by
  letI : IsTopologicalGroup S := topologicalLie ℂ V S
  letI : IsTopologicalGroup L := topologicalLie ℝ X L
  obtain ⟨⟨A,⟨_,ha⟩,_⟩,formula⟩ :=
    RealFormDifferentialExtension.extendDifferential (X := X) (E := E) (F := F)
      L hL hj hsplit f hf
  have hbr := extensionBracket L.subtype f hj hf hsplit.surjective A ha
  obtain ⟨U,b,ho,hu,hb,hb1,db,hm⟩ :=
    LocalHolomorphicIntegration.exists_local_holomorphic_hom (S := P) (H := H) A hbr
  let A' : E →L[ℂ] F := ⟨A,A.continuous_of_finiteDimensional⟩
  have db' : HasFDerivAt (coordMap E F b) A' (unitCoord E P) := db
  have mb : LocalLaw U b := hm
  have hbo : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b 1 := hb 1 hu
  have hpre : (1 : S) ∈ (q : S → P) ⁻¹' U := by
    change q 1 ∈ U
    rw [map_one]
    exact hu
  obtain ⟨Φ,hΦ⟩ := continueHom V hs (ho.preimage hq.continuous) hpre
    (show b (q 1) = 1 by rw [map_one,hb1]) (pullLaw q mb)
  have hbo' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) b (q 1) := by
    rw [map_one]
    exact hbo
  have hol0 : MDifferentiableAt 𝓘(ℂ,V) 𝓘(ℂ,F) Φ 1 := by
    exact (hbo'.comp 1 (hq.mdifferentiable (by decide) 1)).congr_of_eventuallyEq hΦ
  have hol := holomorphicFromOne Φ hol0
  have dq := ((smoothCoordinates ℂ V E q hq (map_one q)).differentiableAt
    (by decide)).hasFDerivAt
  have dcomp := composeCoordinates hq.continuous.continuousAt (map_one q) dq db'
  have dΦ : HasFDerivAt (coordMap V F Φ) (pullDifferential V q A) (unitCoord V S) := by
    refine dcomp.congr_of_eventuallyEq ?_
    filter_upwards [(decodeLimit V S).eventually hΦ] with z hz
    change chartAt F (1 : H) (Φ ((chartAt V (1 : S)).symm z)) =
      chartAt F (1 : H) (b (q ((chartAt V (1 : S)).symm z)))
    rw [hz]
  refine ⟨A,formula A ha,Φ,hol,dΦ,?_,?_⟩
  · intro Ψ hΨ dΨ
    exact uniqueIntegral hs Ψ Φ hΨ hol (pullDifferential V q A) dΨ dΦ
  · have hres := restrictionGerm L.subtype f hj hf A' ha ho hu hbo.continuousAt hb1 db' mb
    have eq : ∀ t, Φ (ι t) = f (p t) := by
      refine equalFromIncrements ht (fun t => Φ (ι t)) (fun t => f (p t))
        (by simp [hι1]) ?_
      intro x
      have ts : Tendsto (fun y => (ι x)⁻¹ * ι y) (𝓝 x) (𝓝 (1 : S)) :=
        incrementLimit hι.continuousAt
      have tl : Tendsto (fun y => (p x)⁻¹ * p y) (𝓝 x) (𝓝 (1 : L)) :=
        incrementLimit hp.continuous.continuousAt
      filter_upwards [ts.eventually hΦ,tl.eventually hres] with y hy hy'
      have he : Φ ((ι x)⁻¹ * ι y) = f ((p x)⁻¹ * p y) := by
        calc
          Φ ((ι x)⁻¹ * ι y) = b (q ((ι x)⁻¹ * ι y)) := hy
          _ = b (L.subtype ((p x)⁻¹ * p y)) := by
            simp only [map_mul,map_inv,hlift]
          _ = f ((p x)⁻¹ * p y) := hy'
      simpa only [map_mul,map_inv] using he
    exact funext eq

end

end NzLean.Algebra.LiftedRealFormIntegration
