import ComplexFiberBundle.Geometry.HodgeVariation.RadialPatchRestriction

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
open MarkedAtlas
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure
open DeRhamCharts DiskParametrix.Projective DiskParametrix.ProductComparison
open MarkedClassification MarkedPoints MarkedSeparation MarkedGluing
open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts
open DeRhamCharts.DifferentialModuli DeRhamCharts.DifferentialModuli.Comparison
open DiskParametrix
open MarkedPatch
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u v
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S] {f : X → S}
    (A : SmoothProjectiveCurves f)

/-- The marking and its inverse on the chosen neighborhood are the
restrictions of one smooth radial product in the given projective
coordinates. The larger coordinate ball and its two smooth maps are
part of the witness. -/
def SmoothProduct (s : S) (N : MarkedNeighborhood A s) : Prop :=
  let P := A.localChart s
  ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Base (A.baseDimension s)) r ⊆ P.e.target ∧
    ∃ (hs : s ∈ P.neighborhood r) (K : ProductChart P.charts r)
      (m : Marking f s (P.neighborhood r)),
      P.Realizes hs K m.chart ∧
      ∃ h : N.domain ⊆ P.neighborhood r,
        (∀ z : ↥N.domain × CurveFiber f s,
          (N.marking.chart z).val = (m.chart (⟨z.1.val,h z.1.property⟩,z.2)).val) ∧
        ∀ y : {x : X // f x ∈ N.domain},
          (N.marking.chart.symm y).2 = (m.chart.symm ⟨y.val,h y.property⟩).2

/-- Restrict both directions using the same larger radial product. -/
theorem SmoothProduct.restrict {s : S} {N : MarkedNeighborhood A s}
    (h : SmoothProduct A s N) (W : Opens ↥N.domain) (hs : (⟨s,N.mem⟩ : ↥N.domain) ∈ W) :
    SmoothProduct A s (Shrink.restrictMark N W hs) := by
  obtain ⟨r,hr,hb,h₀,K,m,hm,hi,hf,hg⟩ := h
  exact ⟨r,hr,hb,h₀,K,m,hm,(Shrink.sub N W).trans hi,
    fun z => hf (Shrink.lift N W z.1,z.2),fun y => hg (Shrink.liftTotal N W y)⟩

private theorem radial_product_patch (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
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
      SmoothProduct A s N ∧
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
  obtain ⟨r,hr,hb,oU,hs,K,m,hM,hfix,hm⟩ := any_marking A hn s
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
  obtain ⟨D,W,hW,φ,k,hk⟩ := on_open_patch A hn s oU hs hd hg hgen m hfix reg
  have hN : SmoothProduct A s N :=
    ⟨r,hr,hb,hs,K,m,hM,Subset.rfl,fun _ => rfl,fun _ => rfl⟩
  exact ⟨N,g,hg,D,W,hW,φ,k,hN,hk⟩

/-- Re-express the open comparison on one marked neighborhood of the
original base. The chart restriction detects every analytic plot. The
comparison respects the marking and is biholomorphic in both directions. -/
theorem smooth_shrunk_patch (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let a := atlas A hn s
    let o := orientation a
    ∃ (N : MarkedNeighborhood A s) (g : ℕ) (_ : 2 ≤ g)
      (D : UnifiedDiskPatch.{u,u} o g) (M : ComplexBase ↥N.domain)
      (φ : ↥N.domain → D.R.base)
      (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val),
      let T := manifoldBase D.R.base (3*g-3)
      let c := D.R.familyCharts D.m
      SmoothProduct A s N ∧
      φ ⟨s,N.mem⟩ = D.R.origin ∧
      ComplexBase.Hol M (Common.base A) Subtype.val ∧
      (∀ (P : Parameter) (p : P.Pts → ↥N.domain),
        (Common.base A).plots P (fun t => (p t).val) → M.plots P p) ∧
      ComplexBase.Hol M T φ ∧
      OrbitDefect.Oriented (surfaceAtlas a) ∧
      OrbitDefect.ProductChart.MarkedCoordinates T (surfaceAtlas a) c ∧
      OrbitDefect.BundleTypes.SurfaceCharts (surfaceAtlas a) c ∧
      (∀ t : ↥N.domain, (⟨N.marking.between ⟨s,N.mem⟩ t,
        (N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
        C(CurveFiber f s,CurveFiber f t.val)).Homotopic ⟨α t,(α t).continuous⟩) ∧
      RelativeCoordinates (X := fun t : ↥N.domain => CurveFiber f t.val) M (fun t => Sum.elim
        (Common.chart (curveCoordinates A) hn t.val)
        (OrbitDefect.markedCurveCharts (α t).symm (c (φ t)))) ∧
      (∀ x, N.marking.fiber ⟨s,N.mem⟩ x = x) ∧
      ∃ k : ∀ t : ↥N.domain, CurveFiber f t.val ≃ₜ Fiber D.R.projection (φ t),
        ∀ t, HolomorphicMap (k t) ∧ HolomorphicMap (k t).symm ∧
          MarkedMaps.Respects o (N.marking.fiber t) (D.R.marking D.m (φ t)) (k t) ∧
          (D.R.marking D.m (φ t)).trans (k t).symm = α t := by
  intro hn _ _ a o
  obtain ⟨N,g,hg,D,W,hs,φ,k,hN,hfix,hc,hv,hφ,ho,hM,hS,hk,hR⟩ := radial_product_patch A s genus
  let R := Shrink.restrictMark N W hs
  let e := Shrink.toW N W
  let M := Common.base (openFamily (openFamily A hn N.domain N.isOpen)
      (open_nonempty f hn N.domain) W W.isOpen)
  let α : ∀ t : ↥R.domain, CurveFiber f s ≃ₜ CurveFiber f t.val :=
    fun t => (D.R.marking D.m (φ (e t))).trans (k (e t)).symm
  refine ⟨R,g,hg,D,Shrink.base e M,fun t => φ (e t),α,SmoothProduct.restrict A hN W hs,hc,?_,?_,?_,ho,hM,hS,?_,?_,hfix,
    fun t => k (e t),?_⟩
  · exact Shrink.rebase_hol e M hv
  · intro P p hp
    exact Shrink.rebase_plots e M P p (Shrink.double_plots N W hn P (fun t => e (p t)) hp)
  · exact Shrink.rebase_hol e M hφ
  · intro t
    exact Shrink.homotopy N W hs t (D.R.marking D.m (φ (e t))) (k (e t)) hfix (hk (e t)).2.2
  · exact Shrink.rebase_relative e M _ hR
  · intro t
    obtain ⟨h1,h2,h3⟩ := hk (e t)
    exact ⟨h1,h2,h3,rfl⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark
end
