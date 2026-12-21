import NonlinearBKNMorphism.Algebra.LieTheory.HomomorphismSheets
import NonlinearBKNMorphism.Algebra.LieTheory.CompactFormProductRetraction
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The component projection is a smooth homomorphism to a zero-dimensional
complex Lie group. Its holomorphic extension has connected image.
-/

noncomputable section
open Set Filter Topology TopologicalSpace ChartedSpace IsManifold
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CentralCover

universe u v w

/-- The universal property of a Lie group complexification. For a test
group the complex manifold condition is given in charts by holomorphic
transition functions, followed by holomorphic multiplication and inversion. -/
def ComplexificationMap (E : Type v) (K : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group K] [TopologicalSpace K]
    [ChartedSpace E K] (G : ComplexManifold.{w}) [Group G.carrier]
    (i : K →* G.carrier) : Prop :=
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,G.model) ∞ i ∧
  ∀ (F H : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [Group H] [TopologicalSpace H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace F H],
    (∀ x y : H, ContDiffOn ℂ ⊤ ((chartAt F y) ∘ (chartAt F x).symm)
      ((chartAt F x).target ∩ (chartAt F x).symm ⁻¹' (chartAt F y).source)) →
    ContMDiff ((𝓘(ℂ,F)).prod (𝓘(ℂ,F))) 𝓘(ℂ,F) ⊤
      (fun p : H × H => p.1 * p.2) →
    ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ⊤ (fun x : H => x⁻¹) →
    ∀ q : K →* H, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ q →
      ∃! f : G.carrier →* H, ContMDiff 𝓘(ℂ,G.model) 𝓘(ℂ,F) ⊤ f ∧ f.comp i = q

private def pointChart (F : Type*) [Zero F] [TopologicalSpace F] [Subsingleton F]
    {Q : Type*} [TopologicalSpace Q] [DiscreteTopology Q] (x : Q) :
    OpenPartialHomeomorph Q F where
  toFun := fun _ => 0
  invFun := fun _ => x
  source := {x}
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun _ _ => mem_singleton _
  left_inv' := fun y hy => (show y = x from hy).symm
  right_inv' := fun _ _ => Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

private def pointAtlas (F Q : Type*) [Zero F] [TopologicalSpace F] [Subsingleton F]
    [TopologicalSpace Q] [DiscreteTopology Q] : ChartedSpace F Q where
  atlas := univ
  chartAt := pointChart F
  mem_chart_source := fun x => mem_singleton x
  chart_mem_atlas := fun _ => mem_univ _

private lemma discreteGerm {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (f : X → Y) (x : X) : f =ᶠ[𝓝 x] fun _ => f x := by
  filter_upwards [(isOpen_discrete ({x} : Set X)).mem_nhds (mem_singleton x)] with y hy
  exact congrArg f (show y = x from hy)

private lemma trivialDiscrete (E : Type v) (K : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group K] [TopologicalSpace K]
    [CompactSpace K] [ChartedSpace E K] (G : ComplexManifold.{w})
    [Group G.carrier] [ConnectedSpace G.carrier] (i : K →* G.carrier)
    (hi : ComplexificationMap E K G i) (Q : Type u) [Group Q]
    (q : K →* Q) (onto : Function.Surjective q)
    (lc : ∀ x : K, (fun y => q y) =ᶠ[𝓝 x] fun _ => q x) :
    ∀ x : K, q x = 1 := by
  classical
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := ⟨rfl⟩
  let F := ULift.{u} (Fin 0) → ℂ
  letI : Subsingleton F := ⟨fun a b => funext fun j => Fin.elim0 j.down⟩
  letI : ChartedSpace F Q := pointAtlas F Q
  have hq : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ q := by
    intro x
    exact (show ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ (fun _ : K => q x) x from
      contMDiffAt_const).congr_of_eventuallyEq (lc x)
  have hcompact : IsCompact (univ : Set Q) := by
    simpa only [image_univ,onto.range_eq] using isCompact_univ.image hq.continuous
  letI : CompactSpace Q := ⟨hcompact⟩
  letI : Finite Q := finiteOfOpenPoints Q (fun _ => isOpen_discrete _)
  letI : Fintype Q := Fintype.ofFinite Q
  have trans (x y : Q) : ContDiffOn ℂ ⊤ ((chartAt F y) ∘ (chartAt F x).symm)
      ((chartAt F x).target ∩ (chartAt F x).symm ⁻¹' (chartAt F y).source) := by
    have h : ((chartAt F y) ∘ (chartAt F x).symm) = (fun _ : F => (0 : F)) :=
      funext fun _ => Subsingleton.elim _ _
    rw [h]
    exact contDiffOn_const
  have cm : ContMDiff ((𝓘(ℂ,F)).prod (𝓘(ℂ,F))) 𝓘(ℂ,F) ⊤
      (fun p : Q × Q => p.1 * p.2) := by
    intro x
    exact (show ContMDiffAt ((𝓘(ℂ,F)).prod (𝓘(ℂ,F))) 𝓘(ℂ,F) ⊤
      (fun _ : Q × Q => x.1 * x.2) x from contMDiffAt_const).congr_of_eventuallyEq
        (discreteGerm (fun p : Q × Q => p.1 * p.2) x)
  have ci : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ⊤ (fun x : Q => x⁻¹) := by
    intro x
    exact (show ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ,F) ⊤ (fun _ : Q => x⁻¹) x from
      contMDiffAt_const).congr_of_eventuallyEq (discreteGerm (fun y : Q => y⁻¹) x)
  obtain ⟨f,⟨hf,he⟩,_⟩ := hi.2 F Q trans cm ci q hq
  have hc : IsClopen ({(1 : Q)} : Set Q) := ⟨isClosed_singleton,isOpen_discrete _⟩
  have hu := (hc.preimage hf.continuous).eq_univ
    ⟨1,show f 1 = (1 : Q) from map_one f⟩
  intro x
  rw [← he]
  change i x ∈ f ⁻¹' ({1} : Set Q)
  rw [hu]
  exact mem_univ _

section Component
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

private lemma mapsComponent (g : K → K) (hg : Continuous g) (h1 : g 1 = 1)
    {x : K} (hx : x ∈ connectedComponent (1 : K)) :
    g x ∈ connectedComponent (1 : K) := by
  have h : IsPreconnected (g '' connectedComponent (1 : K)) :=
    isPreconnected_connectedComponent.image g hg.continuousOn
  exact h.subset_connectedComponent ⟨1,mem_connectedComponent,h1⟩ ⟨x,hx,rfl⟩

private def componentGroup (K : Type*) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] : Subgroup K where
  carrier := connectedComponent (1 : K)
  one_mem' := mem_connectedComponent
  mul_mem' := by
    intro x y hx hy
    let s := connectedComponent (1 : K)
    have hs : IsPreconnected s := isPreconnected_connectedComponent
    have hp : IsPreconnected ((fun p : K × K => p.1 * p.2) '' (s ×ˢ s)) :=
      (hs.prod hs).image _ continuous_mul.continuousOn
    have h1 : (1 : K) ∈ (fun p : K × K => p.1 * p.2) '' (s ×ˢ s) :=
      ⟨(1,1),⟨mem_connectedComponent,mem_connectedComponent⟩,one_mul _⟩
    exact hp.subset_connectedComponent h1 ⟨(x,y),⟨hx,hy⟩,rfl⟩
  inv_mem' := fun hx => mapsComponent (fun x : K => x⁻¹) continuous_inv inv_one hx

private lemma componentNeighborhood (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E K] :
    ∀ᶠ x in 𝓝 (1 : K), x ∈ componentGroup K := by
  let c := chartAt E (1 : K)
  have hs : (1 : K) ∈ c.source := mem_chart_source E _
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source hs))
  have hp : IsPreconnected (c.symm '' Metric.ball (c 1) r) :=
    (convex_ball (c 1) r).isPreconnected.image c.symm
      (c.symm.continuousOn.mono hsub)
  have h1 : (1 : K) ∈ c.symm '' Metric.ball (c 1) r :=
    ⟨c 1,Metric.mem_ball_self hr,c.left_inv hs⟩
  filter_upwards [c.open_source.mem_nhds hs,
    (c.continuousAt hs).tendsto (Metric.ball_mem_nhds _ hr)] with x hx hx'
  exact hp.subset_connectedComponent h1 ⟨c x,hx',c.left_inv hx⟩
end Component

/-- The component group of a compact Lie group has trivial image under
its projection if its complexification is connected. -/
theorem connectedOfComplexification (E : Type v) (K : Type u)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [ChartedSpace E K]
    (G : ComplexManifold.{w}) [Group G.carrier] [ConnectedSpace G.carrier]
    (i : K →* G.carrier) (hi : ComplexificationMap E K G i) : ConnectedSpace K := by
  let N := componentGroup K
  letI : N.Normal := by
    constructor
    intro x hx g
    exact mapsComponent (fun y => g * y * g⁻¹)
      ((continuous_const.mul continuous_id).mul continuous_const)
      (by rw [mul_one,mul_inv_cancel]) hx
  let q := QuotientGroup.mk' N
  have hk (x : K) : q x = 1 ↔ x ∈ N := by
    change x ∈ (QuotientGroup.mk' N).ker ↔ x ∈ N
    rw [QuotientGroup.ker_mk']
  have lc (x : K) : (fun y => q y) =ᶠ[𝓝 x] fun _ => q x := by
    filter_upwards [(tendstoInverseMul x).eventually
      (componentNeighborhood (K := K) E)] with y hy
    have he := (hk (x⁻¹ * y)).mpr hy
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    exact he.symm
  have hq := trivialDiscrete E K G i hi (K ⧸ N) q
    (QuotientGroup.mk'_surjective N) lc
  have he : connectedComponent (1 : K) = univ :=
    eq_univ_of_forall fun x => (hk x).mp (hq x)
  exact { toNonempty := ⟨1⟩
          isPreconnected_univ := by
            rw [← he]
            exact isPreconnected_connectedComponent }

end ComplexFiberBundle.Algebra.LieGroups.CentralCover
end
