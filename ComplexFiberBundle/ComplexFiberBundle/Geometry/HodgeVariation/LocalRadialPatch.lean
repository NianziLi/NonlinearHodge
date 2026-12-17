import ComplexFiberBundle.Geometry.HodgeVariation.RadialFlatComparison
import ComplexFiberBundle.Geometry.HodgeVariation.UniformMovingCoordinates

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison


open DiskParametrix
open MarkedPatch

theorem compose_hol {Y Z R : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace R]
    {M : ComplexBase Y} {N : ComplexBase Z} {P : ComplexBase R}
    {g : Y → Z} {k : Z → R} (hk : ComplexBase.Hol N P k) (hg : ComplexBase.Hol M N g) :
    ComplexBase.Hol M P (k ∘ g) := by
  refine ⟨hk.1.comp hg.1,?_⟩
  intro i j x hx hy
  let v := g ∘ (M.c i).symm
  let a := v x
  have ha : v x ∈ (N.c a).source := N.mem a
  have ht := hg.2 i a x hx ha
  have ht' := (N.c a).map_source ha
  have hu : k ((N.c a).symm (N.c a (v x))) ∈ (P.c j).source := by
    rw [(N.c a).left_inv ha]
    exact hy
  have h := hk.2 a j _ ht' hu
  apply (h.comp x (f := fun z => N.c a (v z)) ht).congr_of_eventuallyEq
  have hv : ContinuousAt v x := hg.1.continuousAt.comp ((M.c i).continuousAt_symm hx)
  filter_upwards [hv ((N.c a).open_source.mem_nhds ha)] with z hz
  exact congrArg (P.c j ∘ k) ((N.c a).left_inv hz).symm

theorem local_base_hol (hn : ∀ t, Nonempty (CurveFiber f t))
    {d n : ℕ} (hd : ∀ t, A.baseDimension t = d)
    {B : Type*} [TopologicalSpace B] [ChartedSpace (Coord n) B]
    [IsManifold 𝓘(ℂ,Coord n) 1 B] (W : Opens S) (φ : S → B)
    (hφ : let _ := baseCharts A hd
          ∀ z ∈ W, ContMDiffAt 𝓘(ℂ,Base d) 𝓘(ℂ,Coord n) 1 φ z) :
    ComplexBase.Hol (Common.base (openFamily A hn W W.isOpen))
      (manifoldBase B n) (fun t => φ t.val) := by
  let _ := baseCharts A hd
  let M := Common.base (openFamily A hn W W.isOpen)
  refine ⟨continuous_iff_continuousAt.mpr fun z =>
    (hφ z.val z.property).continuousAt.comp continuousAt_subtype_val,?_⟩
  intro i j z hz hy
  change Coord (A.baseDimension i.val) at z
  let L := Common.lin (A.baseDimension i.val)
  let k := (A.localChart i.val).e.symm ∘ L.symm
  have h (q : Coord (A.baseDimension i.val)) (hq : q ∈ (M.c i).target) :
      ((M.c i).symm q).val = k q :=
    OpenFamily.chart_symm A W.isOpen i (z := L.symm q) hq
  have h' : k z ∈ W := by rw [← h z hz]; exact ((M.c i).symm z).property
  have hs : ContMDiffAt 𝓘(ℂ,Coord (A.baseDimension i.val)) 𝓘(ℂ,Base d) 1 k z :=
    (base_symm_contMDiffAt A hd i.val (z := L.symm z) hz.1).comp z
      L.symm.contDiff.contDiffAt.contMDiffAt
  have ht := (hφ (k z) h').comp z hs
  have hj : φ (k z) ∈ (chartAt (Coord n) j).source := by rw [← h z hz]; exact hy
  have hu : ContMDiffAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) 1 (chartAt (Coord n) j) (φ (k z)) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ j)) hj
  apply ((contMDiffAt_iff_contDiffAt.mp ((hu.comp z ht))).differentiableAt
    (by simp)).congr_of_eventuallyEq
  filter_upwards [(M.c i).open_target.mem_nhds hz] with q hq
  exact congrArg ((chartAt (Coord n) j) ∘ φ) (h q hq)

variable {Q : Type u} [TopologicalSpace Q] [ChartedSpace ℂ Q]
  [T2Space Q] [CompactSpace Q]

/-- A prescribed smooth marking is compared to a moving patch by a
holomorphic map on a genuine open neighborhood, retaining the actual
fiber equivalences and their marking classes. -/
theorem local_patch [T2Space X] (hn : ∀ t, Nonempty (CurveFiber f t))
    {d : ℕ} (hd : ∀ t, A.baseDimension t = d)
    (a : ComplexAtlas Q) {g : ℕ} (hg : HasGenus Q g) (h2 : 2 ≤ g)
    (m : ∀ t, Q ≃ₜ CurveFiber f t) (s : S) :
    let _ := baseCharts A hd
    let _ := totalCharts A hd
    let _ := charts A hn
    let _ := smoothCharts Q
    let o := orientation a
    RegularMark (Base d) (Base d × ℂ) o m →
    ∃ (D : UnifiedDiskPatch.{u,u} o g) (W : Opens S) (_ : s ∈ W)
      (φ : S → D.R.base),
      φ s = D.R.origin ∧
      ComplexBase.Hol (Common.base (openFamily A hn W W.isOpen))
        (manifoldBase D.R.base (3*g-3)) (fun z => φ z.val) ∧
      ∃ k : ∀ z : W, CurveFiber f z.val ≃ₜ Fiber D.R.projection (φ z.val),
        (∀ z, HolomorphicMap (k z) ∧ HolomorphicMap (k z).symm ∧
          MarkedMaps.Respects o (m z.val) (D.R.marking D.m (φ z.val)) (k z)) ∧
        let _ := D.R.totalCharts
        ∃ F : X → D.R.base × D.X, ∀ (z : W) (x : CurveFiber f z.val),
          ContMDiffAt 𝓘(ℂ,Base d × ℂ) 𝓘(ℂ,Coord (3*g-3) × ℂ) 1 F x.val ∧
          F x.val = (k z x).val := by
  intro _ _ _ _ o hm
  let _ := baseRealManifold A hd
  let _ := (m s).compactSpace
  let _ := (m s).t2Space
  obtain ⟨D,j,hj,hi,he⟩ := UnifiedDiskPatch.realize (atlas A hn s) (m s)
    (hm.direct s) (periodsThroughMarking (m s) hg) h2
  obtain ⟨H,_⟩ := UnifiedDiskPatch.from_trial h2 D A.continuous hm
    (regularTrial A hd hn s) j hj hi
  have hr : MarkedMaps.Respects o (m s) (D.toPatch.m D.toPatch.center) j :=
    ⟨MarkedMaps.unitMark o,rfl,he⟩
  obtain ⟨U,hu,ho,hs⟩ := mem_nhds_iff.mp (nearby_respects H.E hr)
  let W : Opens S := ⟨U,ho⟩
  let l (z : W) : H.E.U := ⟨z.val,(hu z.property).choose⟩
  refine ⟨D,W,hs,H.E.base,H.E.center,?_,fun z => H.E.iso (l z),
    fun z => ⟨H.E.hol (l z),H.E.inv (l z),(hu z.property).choose_spec⟩,H.map,?_⟩
  · exact local_base_hol A hn hd (B := ↥D.R.base) (n := 3*g-3) W H.E.base
      (fun z hz => H.E.analytic z (hu hz).choose)
  · intro z x
    exact ⟨H.hol x.val (by rw [x.property]; exact (l z).property),H.agrees (l z) x⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
