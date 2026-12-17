import ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveGroupManifold

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle NzLean.ComplexGeometry.Theorem237

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
namespace Reduction

variable {R S G Y : ComplexManifold.{0}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]
  (P : PrincipalGeometry R S G) (D : EffectiveGroup G Y)

/-! Glue the quotient principal charts on the original base cover.
In frame i, the quotient label changes to q(gᵢⱼ) h in frame j. -/

abbrev productI (S H : ComplexManifold.{0}) := (modelI S).prod (modelI H)

def change (i j : S.carrier) (x : S.carrier × D.H.carrier) :=
  (x.1, D.q (transG P i j x.1) * x.2)

theorem change_diff (i j : S.carrier) (x : S.carrier × D.H.carrier)
    (hi : x.1 ∈ (baseCover P).U i) (hj : x.1 ∈ (baseCover P).U j) :
    MDifferentiableAt (productI S D.H) (productI S D.H) (change P D i j) x := by
  have ht : MDifferentiableAt (productI S D.H) (modelI G)
      (fun z : S.carrier × D.H.carrier => transG P i j z.1) x :=
    (transG_hol P i j x.1 hi hj).comp x mdifferentiableAt_fst
  have hq := (D.hol _).comp x ht
  exact mdifferentiableAt_fst.prodMk
    ((D.mul_hol _).comp x (hq.prodMk mdifferentiableAt_snd))

def core : FiberBundleCore S.carrier S.carrier D.H.carrier where
  baseSet := (baseCover P).U
  isOpen_baseSet := (baseCover P).op
  indexAt := id
  mem_baseSet_at := (baseCover P).center
  coordChange i j s g := D.q (transG P i j s) * g
  coordChange_self i s hi g := by
    have he : transG P i i s = 1 := congrArg Prod.snd (frame_chart P i s hi)
    rw [he,map_one,one_mul]
  coordChange_comp i j k s hs g := by
    rw [transG_cocycle P i j k s hs.1.1 hs.1.2 hs.2,map_mul,mul_assoc]
  continuousOn_coordChange i j := by
    intro x hx
    exact (change_diff P D i j x hx.1.1 hx.1.2).continuousAt.snd.continuousWithinAt

abbrev Total := (core P D).TotalSpace
abbrev tab (i : S.carrier) := ((core P D).localTriv i).toOpenPartialHomeomorph

theorem transition (i j : S.carrier) (p : S.carrier × D.H.carrier)
    (hi : p.1 ∈ (baseCover P).U i) (hj : p.1 ∈ (baseCover P).U j) :
    tab P D j ((tab P D i).symm p) = change P D i j p := by
  change (p.1, D.q (transG P p.1 j p.1) * (D.q (transG P i p.1 p.1) * p.2)) =
    (p.1, D.q (transG P i j p.1) * p.2)
  rw [← mul_assoc, ← map_mul, ← transG_cocycle P i p.1 j p.1 hi ((baseCover P).center p.1) hj]

theorem tab_diff (i j : S.carrier) (p : S.carrier × D.H.carrier)
    (hi : p ∈ (tab P D i).target) (hj : (tab P D i).symm p ∈ (tab P D j).source) :
    MDifferentiableAt (productI S D.H) (productI S D.H)
      (tab P D j ∘ (tab P D i).symm) p := by
  have h₁ : p.1 ∈ (baseCover P).U i := hi.1
  have h₂ : p.1 ∈ (baseCover P).U j := hj
  refine (change_diff P D i j p h₁ h₂).congr_of_eventuallyEq ?_
  have openPair := ((baseCover P).op i).inter ((baseCover P).op j)
  filter_upwards [continuousAt_fst.eventually_mem (openPair.mem_nhds ⟨h₁,h₂⟩)]
    with x hx using transition P D i j x hx.1 hx.2

theorem hausdorff : T2Space (Total P D) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro a b h
  by_cases e : a.1 = b.1
  · let c := tab P D a.1
    have ha : a ∈ c.source := (baseCover P).center _
    have hb : b ∈ c.source := show b.1 ∈ (baseCover P).U a.1 from
      e.symm ▸ (baseCover P).center b.1
    have ne : c a ≠ c b := fun he => h (c.injOn ha hb he)
    exact (c.continuousAt ha).tendsto.disjoint (disjoint_nhds_nhds.mpr ne)
      (c.continuousAt hb).tendsto
  · have cp : Continuous (core P D).proj := FiberBundle.continuous_proj _ _
    exact (cp.tendsto a).disjoint (disjoint_nhds_nhds.mpr e) (cp.tendsto b)

theorem countableAtlas : SecondCountableTopology (Total P D) := by
  have : ProperSpace S.model := FiniteDimensional.proper ℂ S.model
  have : LocallyCompactSpace S.carrier := ChartedSpace.locallyCompactSpace S.model S.carrier
  obtain ⟨I,hI,hcov⟩ := countable_cover_nhds_of_sigmaCompact fun i : S.carrier =>
    ((baseCover P).op i).mem_nhds ((baseCover P).center i)
  let _ := hI.toEncodable
  have : ∀ i : I, SecondCountableTopology (tab P D i.val).source :=
    fun i => (tab P D i.val).secondCountableTopology_source
  apply secondCountableTopology_of_countable_cover (fun i : I => (tab P D i.val).open_source)
  apply Set.eq_univ_of_forall
  intro x
  have hx : x.1 ∈ ⋃ i ∈ I, (baseCover P).U i := by rw [hcov]; trivial
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩

end Reduction
end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
end
