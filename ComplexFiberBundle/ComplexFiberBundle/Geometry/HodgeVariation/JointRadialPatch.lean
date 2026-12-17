import ComplexFiberBundle.Geometry.HodgeVariation.LocalRadialPatch
import ComplexFiberBundle.Geometry.HodgeVariation.JointChartComparison

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
  (A : SmoothProjectiveCurves f)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison


open DiskParametrix
open MarkedPatch

private theorem compose_marked {Y Z Q L : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Q] [TopologicalSpace L]
    [ChartedSpace ℂ Y] [ChartedSpace ℂ Z] [ChartedSpace ℂ Q]
    [ChartedSpace Plane L] {o : SurfaceOrientation L}
    {a : L ≃ₜ Y} {b : L ≃ₜ Z} {c : L ≃ₜ Q}
    (u : Y ≃ₜ Z) (v : Z ≃ₜ Q)
    (hu : HolomorphicMap u) (hi : HolomorphicMap u.symm)
    (he : MarkedMaps.Respects o a b u)
    (hv : HolomorphicMap v ∧ HolomorphicMap v.symm ∧ MarkedMaps.Respects o b c v) :
    HolomorphicMap (u.trans v) ∧ HolomorphicMap (u.trans v).symm ∧
      MarkedMaps.Respects o a c (u.trans v) := by
  have h₁ := MarkedMaps.hol_trans hu hv.1
  have h₂ := MarkedMaps.hol_trans hv.2.1 hi
  exact ⟨h₁,h₂,he.trans hv.2.2⟩

theorem on_open_patch (hn : ∀ t, Nonempty (CurveFiber f t)) (s : S)
    {U : Set S} (oU : IsOpen U) (h₀ : s ∈ U) [T2Space ↥(f ⁻¹' U)]
    [T2Space (CurveFiber f s)] [CompactSpace (CurveFiber f s)]
    {d : ℕ} (hd : ∀ t, (openFamily A hn U oU).baseDimension t = d)
    {g : ℕ} (hg : 2 ≤ g) (hgen : HasGenus (CurveFiber f s) g) (m : Marking f s U) (hfix : ∀ x, m.fiber ⟨s,h₀⟩ x = x) :
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let a := atlas A hn s
    let o := orientation a
    (let _ := baseCharts (openFamily A hn U oU) hd
     let _ := totalCharts (openFamily A hn U oU) hd
     let _ := charts (openFamily A hn U oU) (open_nonempty f hn U)
     RegularMark (Base d) (Base d × ℂ) o (marking m)) →
    ∃ (D : UnifiedDiskPatch.{u,u} o g) (W : Opens ↥U)
      (hs : (⟨s,h₀⟩ : ↥U) ∈ W)
      (φ : ↥W → D.R.base)
      (k : ∀ z : W, CurveFiber f z.val.val ≃ₜ Fiber D.R.projection (φ z)),
      let M := Common.base (openFamily (openFamily A hn U oU)
        (open_nonempty f hn U) W W.isOpen)
      let T := manifoldBase D.R.base (3*g-3)
      let c := D.R.familyCharts D.m
      let β : ∀ z : W, CurveFiber f z.val.val ≃ₜ CurveFiber f s :=
        fun z => (k z).trans (D.R.marking D.m (φ z)).symm
      (∀ x, m.fiber ⟨s,h₀⟩ x = x) ∧ φ ⟨⟨s,h₀⟩,hs⟩ = D.R.origin ∧
      ComplexBase.Hol M (Common.base A) (fun z => z.val.val) ∧ ComplexBase.Hol M T φ ∧
      OrbitDefect.Oriented (surfaceAtlas a) ∧
      OrbitDefect.ProductChart.MarkedCoordinates T (surfaceAtlas a) c ∧
      OrbitDefect.BundleTypes.SurfaceCharts (surfaceAtlas a) c ∧
      (∀ z, HolomorphicMap (k z) ∧ HolomorphicMap (k z).symm ∧
        MarkedMaps.Respects o (m.fiber z.val) (D.R.marking D.m (φ z)) (k z)) ∧
      RelativeCoordinates (X := fun z : ↥W => CurveFiber f z.val.val) M (fun z => Sum.elim
        (Common.chart (curveCoordinates A) hn z.val.val)
        (OrbitDefect.markedCurveCharts (β z) (c (φ z)))) := by
  intro _ _ a o reg
  let R := openFamily A hn U oU
  let n := open_nonempty f hn U
  let _ := baseCharts R hd
  let _ := totalCharts R hd
  let _ := charts R n
  obtain ⟨D,W,hw,ψ,hc,hφ,I,hI,F,hF⟩ := local_patch R n hd a hgen hg (marking m) ⟨s,h₀⟩ reg
  let k (z : W) := (openFiber f U z.val).symm.trans (I z)
  have hv := compose_hol (open_base_hol A hn oU) (open_base_hol R n W.isOpen)
  obtain ⟨ho,hm,hc',_⟩ := UnifiedDiskPatch.marked_atlas a D
  refine ⟨D,W,hw,fun z => ψ z.val,k,hfix,hc,hv,hφ,ho,hm,hc',?_,?_⟩
  · intro z
    have h := open_bihol A hn oU z.val
    have he : MarkedMaps.Respects o (m.fiber z.val) (marking m z.val)
        (openFiber f U z.val).symm := ⟨MarkedMaps.unitMark o,rfl,fun _ => rfl⟩
    have hh := compose_marked (a := m.fiber z.val) (b := marking m z.val)
      (c := D.R.marking D.m (ψ z.val)) (o := o)
      (openFiber f U z.val).symm (I z) h.2 h.1 he (hI z)
    exact hh
  · exact combine_chart A hn oU hd (fun z : W => z.val) D.R D.m (fun z => ψ z.val) k
      hv hφ F (fun z x => hF z ((openFiber f U z.val).symm x))


/-- Use a genuine disk family as the target of the local comparison.
The marking and every source fiber are those of the original family. -/
theorem radial_patch (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let a := atlas A hn s
    let o := orientation a
    ∃ (N : MarkedNeighborhood A s) (g : ℕ) (_ : 2 ≤ g)
      (D : UnifiedDiskPatch.{u,u} o g) (W : Opens ↥N.domain)
      (hs : (⟨s,N.mem⟩ : ↥N.domain) ∈ W)
      (φ : ↥W → D.R.base)
      (k : ∀ z : W, CurveFiber f z.val.val ≃ₜ Fiber D.R.projection (φ z)),
      let M := Common.base (openFamily (openFamily A hn N.domain N.isOpen)
        (open_nonempty f hn N.domain) W W.isOpen)
      let T := manifoldBase D.R.base (3*g-3)
      let c := D.R.familyCharts D.m
      let β : ∀ z : W, CurveFiber f z.val.val ≃ₜ CurveFiber f s :=
        fun z => (k z).trans (D.R.marking D.m (φ z)).symm
      (∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x) ∧ φ ⟨⟨s,N.mem⟩,hs⟩ = D.R.origin ∧
      ComplexBase.Hol M (Common.base A) (fun z => z.val.val) ∧ ComplexBase.Hol M T φ ∧
      OrbitDefect.Oriented (surfaceAtlas a) ∧
      OrbitDefect.ProductChart.MarkedCoordinates T (surfaceAtlas a) c ∧
      OrbitDefect.BundleTypes.SurfaceCharts (surfaceAtlas a) c ∧
      (∀ z, HolomorphicMap (k z) ∧ HolomorphicMap (k z).symm ∧
        MarkedMaps.Respects o (N.marking.fiber z.val) (D.R.marking D.m (φ z)) (k z)) ∧
      RelativeCoordinates (X := fun z : ↥W => CurveFiber f z.val.val) M (fun z => Sum.elim
        (Common.chart (curveCoordinates A) hn z.val.val)
        (OrbitDefect.markedCurveCharts (β z) (c (φ z)))) := by
  intro hn _ _ a o
  obtain ⟨g,hg,hgen⟩ := genus s
  obtain ⟨r,_,_,oU,hs,K,m,hM,hfix,hm⟩ := any_marking A hn s
  let P := A.localChart s
  let U := P.neighborhood r
  let N : MarkedNeighborhood A s := ⟨U,oU,hs,fun _ h => h.1,m⟩
  let R := openFamily A hn U oU
  let n := open_nonempty f hn U
  let hd := common_dimension A hn oU
  let _ := baseCharts R hd
  let _ := totalCharts R hd
  let _ := charts R n
  let _ := separated A s r
  let _ : T2Space (CurveFiber f s) := (openFiber f U ⟨s,hs⟩).t2Space
  let _ : CompactSpace (CurveFiber f s) := (compact_regular A s).1
  have val (u : ↥U) (x : CurveFiber f s) : (marking m u x).val = m.chart (u,x) :=
    Subtype.ext rfl
  have smooth := joint_forward A hn oU hs hd m hM
  have inverse := joint_backward A hn oU hs hd m hM
  have direct (u : ↥U) : DirectMark o (marking m u) :=
    open_direct A hn oU u (o := o) (m := m.fiber u) (hm u)
  have left (u : ↥U) (x : CurveFiber f s) : (m.chart.symm (marking m u x).val).2 = x := by
    rw [val,m.chart.symm_apply_apply]
  have reg := regularMark R hd n o (marking m) direct
    (smooth.congr fun z => val z.1 z.2) (fun y => (m.chart.symm y).2) left inverse
  exact ⟨N,g,hg,on_open_patch A hn s oU hs hd hg hgen m hfix reg⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
