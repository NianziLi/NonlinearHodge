import ComplexFiberBundle.Geometry.HodgeVariation.RadialFamilyComparison
import ComplexFiberBundle.Geometry.HodgeVariation.HodgeClassifiedMarking

noncomputable section

open Set Filter Topology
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
open DeRhamCharts.DifferentialModuli.Comparison.Universal


theorem open_base_hol (hn : ∀ t, Nonempty (CurveFiber f t)) {U : Set S} (oU : IsOpen U) :
    ComplexBase.Hol (Common.base (openFamily A hn U oU)) (Common.base A) Subtype.val := by
  refine ⟨continuous_subtype_val,?_⟩
  intro i j z hz hj
  let r := Common.base (openFamily A hn U oU)
  let t := Common.base A
  have h (w : Coord (A.baseDimension i.val)) (hw : w ∈ (r.c i).target) :
      ((r.c i).symm w).val = (t.c i.val).symm w :=
    OpenFamily.chart_symm A oU i (z := (Common.lin _).symm w) hw
  have hz' : z ∈ (t.c i.val).target := hz.1
  have hj' : (t.c i.val).symm z ∈ (t.c j).source := by rw [← h z hz]; exact hj
  apply (t.change i.val j z hz' hj').congr_of_eventuallyEq
  filter_upwards [(r.c i).open_target.mem_nhds hz] with w hw
  exact congrArg (t.c j) (h w hw)

/-- The marking is the actual radial trivialization.  In particular it
uses no new identification of the underlying surfaces on the fibers. -/
theorem any_marking (hn : ∀ t, Nonempty (CurveFiber f t)) (s : S) :
    let P := A.localChart s
    let _ := charts A hn s
    let _ := smoothCharts (CurveFiber f s)
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Base (A.baseDimension s)) r ⊆ P.e.target ∧
      IsOpen (P.neighborhood r) ∧ ∃ hs : s ∈ P.neighborhood r,
      ∃ T : ProductChart P.charts r,
      ∃ M : Marking f s (P.neighborhood r),
        P.Realizes hs T M.chart ∧
        (∀ x, M.fiber ⟨s,hs⟩ x = x) ∧
        ∀ u : ↥(P.neighborhood r),
          let _ := charts A hn u.val
          DirectMark (orientation (atlas A hn s)) (M.fiber u) := by
  let P := A.localChart s
  obtain ⟨r,hr,hsub,ho,hs,T,F,hF⟩ := smoothRadialAnyGenus f A s
  have hc := chartContinuous P A.continuous hs T F hF
  let M : Marking f s (P.neighborhood r) :=
    ⟨F,hF.1,hF.2.2.2.1,continuous_subtype_val.comp hc.1,continuous_snd.comp hc.2⟩
  refine ⟨r,hr,hsub,ho,hs,T,M,hF,fun x => Subtype.ext (hF.2.1 x),?_⟩
  intro u
  exact fiber_mark A hn (M.fiber u) T u.property (fun y => hF.2.2.1 (u,y))


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}

/-- The classifying map for the radial neighborhood also computes
the flat product on every fiber. Only the genus at the chosen point
is used to determine the dimension of the classifying space. -/
theorem radial_flat_marked (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let o := orientation (atlas A hn s)
    let B := ↥(smoothClasses.{u,u} o)
    ∃ (N : MarkedNeighborhood A s) (_tb : TopologicalSpace B)
      (M : ComplexBase ↥N.domain) (T : ComplexBase B) (φ : ↥N.domain → B)
      (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val),
      ComplexBase.Hol M (Common.base A) Subtype.val ∧ ComplexBase.Hol M T φ ∧
      (∀ t : ↥N.domain,
        let R := openFamily A hn N.domain N.isOpen
        let n := open_nonempty f hn N.domain
        let _ := charts R n
        ∃ I : Iso o (chosen o (φ t)) (MarkedPoints.curve (atlas R n)
          (onRestriction N (openFiber f N.domain)) t),
          ((chosen o (φ t)).mark.trans I.e).trans (openFiber f N.domain t) = α t) ∧
      (∀ t : ↥N.domain,
        (⟨N.marking.between ⟨s,N.mem⟩ t,(N.marking.between ⟨s,N.mem⟩ t).continuous⟩ :
          C(CurveFiber f s,CurveFiber f t.val)).Homotopic ⟨α t,(α t).continuous⟩) ∧
      (∀ t : ↥N.domain,
        ∃ I : (chosen o (φ t)).X ≃ₜ CurveFiber f t.val,
          HolomorphicMap I ∧ HolomorphicMap I.symm ∧ (chosen o (φ t)).mark.trans I = α t) ∧
      ∀ (t : ↥N.domain) (x : FiberSpace L (curveCoordinates A) t.val)
        (y : FiberSpace L (curveCoordinates A) s),
        ((flatProduct N L).τ
          ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact t.property⟩).2 = y ↔
        flatValue x = pullClass (LieCharts.ofComplex e L) (α t).symm (flatValue y) := by
  intro hn cX cSurf o B
  obtain ⟨g,hg,hgen⟩ := genus s
  obtain ⟨r,hr,he,oU,hs,K,m,hM,hfix,hm⟩ := any_marking A hn s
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
  obtain ⟨tb,cb,tt,ct,hb,hb',ht,ht',hp,H⟩ := classify_projective_of_regular
    (classify_regular_trials.{u,u,v} o hgen hg)
  have val (u : ↥U) (x : CurveFiber f s) : (marking m u x).val = m.chart (u,x) :=
    Subtype.ext rfl
  have smooth := joint_forward A hn oU hs hd m hM
  have inverse := joint_backward A hn oU hs hd m hM
  have direct (u : ↥U) : DirectMark o (marking m u) :=
    open_direct A hn oU u (o := o) (m := m.fiber u) (hm u)
  have left (u : ↥U) (x : CurveFiber f s) : (m.chart.symm (marking m u x).val).2 = x := by
    rw [val,m.chart.symm_apply_apply]
  obtain ⟨φ,⟨hφ,E,hE,_⟩,_⟩ := H ↥U ↥(f ⁻¹' U) (openProjection f U) R
    (A.baseDimension s) hd n (marking m) direct (smooth.congr fun z => val z.1 z.2)
    (fun y => (m.chart.symm y).2) left inverse
  obtain ⟨I,hI,hhol,hτ⟩ := classified_marking N (openFiber f U) o (atlas R n) (chosen o) φ
    L hfix (open_bihol A hn oU) hE.1 (fun t => (chosen_spec o (φ t)).2)
  refine ⟨N,tb,Common.base R,manifoldBase B (3*g-3),φ,
    surfaceMap N (openFiber f U) o (atlas R n) (chosen o) φ I,
    open_base_hol A hn oU,base_hol R hd hφ,fun t => ⟨I t,rfl⟩,
    marking_homotopy N (openFiber f U) o (atlas R n) (chosen o) φ I hfix,?_,hτ⟩
  exact fun t => ⟨(I t).e.trans (openFiber f U t),(hhol t).1,(hhol t).2,rfl⟩

theorem radial_flat (s : S) (genus : ∀ t, ∃ g, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (L : ComplexLieChart e) :
    let hn := Common.fiber_nonempty genus
    let _ := charts A hn
    let _ := smoothCharts (CurveFiber f s)
    let o := orientation (atlas A hn s)
    let B := ↥(smoothClasses.{u,u} o)
    ∃ (N : MarkedNeighborhood A s) (_tb : TopologicalSpace B)
      (M : ComplexBase ↥N.domain) (T : ComplexBase B) (φ : ↥N.domain → B)
      (α : ∀ t : ↥N.domain, CurveFiber f s ≃ₜ CurveFiber f t.val),
      ComplexBase.Hol M (Common.base A) Subtype.val ∧ ComplexBase.Hol M T φ ∧
      (∀ t : ↥N.domain,
        ∃ I : (chosen o (φ t)).X ≃ₜ CurveFiber f t.val,
          HolomorphicMap I ∧ HolomorphicMap I.symm ∧ (chosen o (φ t)).mark.trans I = α t) ∧
      ∀ (t : ↥N.domain) (x : FiberSpace L (curveCoordinates A) t.val)
        (y : FiberSpace L (curveCoordinates A) s),
        ((flatProduct N L).τ
          ⟨x.val,show x.val.val.1 ∈ N.domain by rw [x.property];exact t.property⟩).2 = y ↔
        flatValue x = pullClass (LieCharts.ofComplex e L) (α t).symm (flatValue y) := by
  intro hn cX cSurf o B
  obtain ⟨N,tb,M,T,φ,α,hv,hφ,_,_,hi,hτ⟩ := radial_flat_marked A s genus L
  exact ⟨N,tb,M,T,φ,α,hv,hφ,hi,hτ⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.RadialMark

end
